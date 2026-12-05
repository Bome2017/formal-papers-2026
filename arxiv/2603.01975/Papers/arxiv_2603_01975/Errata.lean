module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raquel Bosch-Romeu, Antonio Falcó,
   osé-Antonio Rodríguez-Gallego, "Density-Matrix Spectral Embeddings for Categorical Data:
   Operator Structure and Stability", arXiv:2603.01975 (v1), https://arxiv.org/abs/2603.01975.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_01975.SubspaceStability

import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Explicit Genuine-Carrier Counterexamples to Factor-1 Davis–Kahan Statements

This module provides self-contained, compiling Lean 4 counterexamples under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) demonstrating that the factor-`1` Davis–Kahan
bounds stated in `arXiv:2603.01975v1` under only a one-sided spectral gap
`δ = λ_r(A) - λ_{r+1}(A) > 0` require either a two-sided/cross-gap condition or the universal
factor `2` established in `Papers.arxiv_2603_01975.SubspaceStability`.

## Statement discrepancies formalized

1. **`thm:davis_kahan_general` (`DMM_paper_v1.tex:673–690`)**:
   `not_davis_kahan_general_factor_one` constructs `2 × 2` real symmetric matrices
   `A = diag(1, 0)` and `Atilde = [[1/2, 1/4], [1/4, 1/2]]` with `r = 1`, `δ = 1`, and
   non-orthogonal top-`1` eigenvectors (`sinThetaNorm = 1 / √2`), violating `sinThetaNorm ≤ ‖E‖ / δ`
   since `‖Atilde - A‖ / δ = √5 / 4 < 1 / √2`.
2. **`thm:davis_kahan_stability` (`DMM_paper_v1.tex:721–730`)**:
   `not_davis_kahan_stability_factor_one` constructs `d = 2, k = 2, r = 1` categorical simplex
   profiles `p_0 = p_1 = (9/25, 16/25)` (`δ_1 = 1 > 0`, `PopulationGapAssumption p 1`) and empirical
   profiles `pHat_0 = (9/25, 16/25)`, `pHat_1 = (16/25, 9/25)` realized by a genuine `50`-sample
   valid survey dataset (`errataStabilityDataset`), showing
   `‖ρHat_★ - ρ_★‖ / δ_1 = 7 / 50 < (5 * √2)⁻¹ = sinThetaNorm`.
3. **`cor:rho_hat_rho_embedding_equivalence` (`DMM_paper_v1.tex:1166–1186`)**:
   `not_rho_hat_rho_embedding_equivalence_factor_one` constructs a `25`-sample valid survey dataset
   `errataEquivDataset` with `q = 1`, `m = ![3]`, `d = 3`, `k = 5`, `r = 2`, and class counts
   `(6, 6, 3, 3, 7)`, proving `sinThetaNorm U_D U_CN = 1` strictly exceeds both
   `‖ρ_D - ρ_CN‖ / δ = 4 / 5` and `(‖Ψ̂‖² * δ_w) / δ = 4 / 5`.
-/

public section

namespace Papers.arxiv_2603_01975

section ErrataCounterexamples

open scoped BigOperators Matrix Matrix.Norms.L2Operator InnerProductSpace

/-! ### Private Spectral and Operator-Norm Helpers -/

private theorem errata_mulVec_toEuclideanLin {d m : ℕ} (A : Matrix (Fin d) (Fin m) ℝ)
    (v : EuclideanSpace ℝ (Fin m)) : (A.toEuclideanLin v).ofLp = A *ᵥ v.ofLp := rfl

private theorem errata_mul_toEuclideanLin {d m n : ℕ} (A : Matrix (Fin d) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    (A * B).toEuclideanLin v = A.toEuclideanLin (B.toEuclideanLin v) := by
  ext i; exact (congrFun (Matrix.mulVec_mulVec v.ofLp A B) i).symm

/-- If a real symmetric `d × d` matrix `P` (`0 < d`) satisfies `P * P = c • 1` with `0 ≤ c`, then
its `L2Operator` norm equals `√c`. -/
private theorem errata_l2_opNorm_eq_sqrt_of_sq_eq_smul_one {d : ℕ} (hd : 0 < d)
    {P : Matrix (Fin d) (Fin d) ℝ} (hP : P.IsHermitian) {c : ℝ} (hc : 0 ≤ c)
    (hsq : P * P = c • (1 : Matrix (Fin d) (Fin d) ℝ)) :
    ‖P‖ = Real.sqrt c := by
  have hsym : P.toEuclideanLin.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hP
  have hv_norm (v : EuclideanSpace ℝ (Fin d)) : ‖P.toEuclideanLin v‖ = Real.sqrt c * ‖v‖ := by
    have hnorm_sq : ‖P.toEuclideanLin v‖ ^ 2 = (Real.sqrt c * ‖v‖) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, hsym v (P.toEuclideanLin v),
        ← errata_mul_toEuclideanLin, hsq]
      have hsmul : (c • (1 : Matrix (Fin d) (Fin d) ℝ)).toEuclideanLin v = c • v := by
        ext i; simp
      rw [hsmul, inner_smul_right, real_inner_self_eq_norm_sq, mul_pow, Real.sq_sqrt hc]
    exact (pow_left_inj₀ (norm_nonneg _)
      (mul_nonneg (Real.sqrt_nonneg c) (norm_nonneg v)) two_ne_zero).mp hnorm_sq
  refine le_antisymm ?_ ?_
  · rw [← Matrix.spectralNorm_eq_l2OpNorm, Matrix.spectralNorm_le_iff (Real.sqrt_nonneg c)]
    intro v; rw [hv_norm v]
  · let v₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
    have hv₀ : ‖v₀‖ = 1 := by simp [v₀]
    calc Real.sqrt c = Real.sqrt c * ‖v₀‖ := by rw [hv₀, mul_one]
      _ = ‖P.toEuclideanLin v₀‖ := (hv_norm v₀).symm
      _ ≤ ‖P‖ * ‖v₀‖ := Matrix.l2_opNorm_mulVec P v₀
      _ = ‖P‖ := by rw [hv₀, mul_one]

/-- Exact sorted eigenvalues of a `2 × 2` real Hermitian matrix with characteristic polynomial
`(X - C λ₀) * (X - C λ₁)` and `λ₁ ≤ λ₀`. -/
private theorem errata_eigenvalues₀_two_of_charpoly {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : A.IsHermitian) {lam0 lam1 : ℝ} (hord : lam1 ≤ lam0)
    (hchar : A.charpoly = (Polynomial.X - Polynomial.C lam0) * (Polynomial.X - Polynomial.C lam1)) :
    hA.eigenvalues₀ ⟨0, by decide⟩ = lam0 ∧ hA.eigenvalues₀ ⟨1, by decide⟩ = lam1 := by
  have hroots : ({lam0, lam1} : Multiset ℝ) = Multiset.map hA.eigenvalues₀ Finset.univ.val := by
    have h1 := hA.roots_charpoly_eq_eigenvalues₀
    rw [hchar, Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
      (Polynomial.X_sub_C_ne_zero _)), Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C] at h1
    simpa [Function.comp_def] using h1
  have hmem (i : Fin (Fintype.card (Fin 2))) :
      hA.eigenvalues₀ i ∈ ({lam0, lam1} : Multiset ℝ) := by
    rw [hroots]; exact Multiset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩
  have hle0 (i : Fin (Fintype.card (Fin 2))) : hA.eigenvalues₀ i ≤ lam0 := by
    rcases Multiset.mem_cons.mp (hmem i) with h | hm
    · linarith
    · have h := Multiset.mem_singleton.mp hm; linarith
  rcases Multiset.mem_map.mp (hroots ▸ show lam0 ∈ ({lam0, lam1} : Multiset ℝ) by simp) with
    ⟨i₀, -, hi₀⟩
  have h0 : hA.eigenvalues₀ ⟨0, by decide⟩ = lam0 :=
    le_antisymm (hle0 _) (hi₀ ▸ hA.eigenvalues₀_antitone (Fin.zero_le i₀))
  have huniv : (Finset.univ : Finset (Fin (Fintype.card (Fin 2)))).val =
      {⟨0, by decide⟩, ⟨1, by decide⟩} := by decide
  rw [huniv] at hroots
  have hsum : lam0 + lam1 =
      hA.eigenvalues₀ ⟨0, by decide⟩ + hA.eigenvalues₀ ⟨1, by decide⟩ := by
    have hs := congrArg Multiset.sum hroots
    simpa using hs
  exact ⟨h0, by linarith⟩

/-- Exact sorted eigenvalues `d 0 ≥ d 1 ≥ d 2` of a `3 × 3` diagonal matrix `Matrix.diagonal d`. -/
private theorem errata_eigenvalues₀_diagonal_three {d : Fin 3 → ℝ}
    (hd01 : d 1 ≤ d 0) (hd12 : d 2 ≤ d 1) :
    (Matrix.isHermitian_diagonal_iff.mpr (fun i ↦ star_trivial (d i))).eigenvalues₀
        ⟨0, by decide⟩ = d 0 ∧
    (Matrix.isHermitian_diagonal_iff.mpr (fun i ↦ star_trivial (d i))).eigenvalues₀
        ⟨1, by decide⟩ = d 1 ∧
    (Matrix.isHermitian_diagonal_iff.mpr (fun i ↦ star_trivial (d i))).eigenvalues₀
        ⟨2, by decide⟩ = d 2 := by
  let hA := Matrix.isHermitian_diagonal_iff.mpr (fun i : Fin 3 ↦ star_trivial (d i))
  have hchar : (Matrix.diagonal d).charpoly =
      (Polynomial.X - Polynomial.C (d 0)) * (Polynomial.X - Polynomial.C (d 1)) *
        (Polynomial.X - Polynomial.C (d 2)) := by
    rw [Matrix.charpoly_diagonal, Fin.prod_univ_three]
  have hroots : ({d 0, d 1, d 2} : Multiset ℝ) = Multiset.map hA.eigenvalues₀ Finset.univ.val := by
    have h1 := hA.roots_charpoly_eq_eigenvalues₀
    have hne01 :
        (Polynomial.X - Polynomial.C (d 0)) * (Polynomial.X - Polynomial.C (d 1)) ≠ 0 :=
      mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)
    rw [hchar, Polynomial.roots_mul (mul_ne_zero hne01 (Polynomial.X_sub_C_ne_zero _)),
      Polynomial.roots_mul hne01, Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C,
      Polynomial.roots_X_sub_C] at h1
    simpa [Function.comp_def, add_assoc] using h1
  have hmem (i : Fin (Fintype.card (Fin 3))) :
      hA.eigenvalues₀ i ∈ ({d 0, d 1, d 2} : Multiset ℝ) := by
    rw [hroots]; exact Multiset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩
  have hle_d0 (i : Fin (Fintype.card (Fin 3))) : hA.eigenvalues₀ i ≤ d 0 := by
    rcases Multiset.mem_cons.mp (hmem i) with h | hm
    · linarith
    · rcases Multiset.mem_cons.mp hm with h | hm'
      · linarith
      · have h := Multiset.mem_singleton.mp hm'; linarith
  have hd2_le (i : Fin (Fintype.card (Fin 3))) : d 2 ≤ hA.eigenvalues₀ i := by
    rcases Multiset.mem_cons.mp (hmem i) with h | hm
    · linarith
    · rcases Multiset.mem_cons.mp hm with h | hm'
      · linarith
      · have h := Multiset.mem_singleton.mp hm'; linarith
  rcases Multiset.mem_map.mp (hroots ▸ show d 0 ∈ ({d 0, d 1, d 2} : Multiset ℝ) by simp) with
    ⟨i₀, -, hi₀⟩
  rcases Multiset.mem_map.mp (hroots ▸ show d 2 ∈ ({d 0, d 1, d 2} : Multiset ℝ) by simp) with
    ⟨i₂, -, hi₂⟩
  have h0 : hA.eigenvalues₀ ⟨0, by decide⟩ = d 0 :=
    le_antisymm (hle_d0 _) (hi₀ ▸ hA.eigenvalues₀_antitone (Fin.zero_le i₀))
  have h2 : hA.eigenvalues₀ ⟨2, by decide⟩ = d 2 :=
    le_antisymm (hi₂ ▸ hA.eigenvalues₀_antitone (Fin.le_last i₂)) (hd2_le _)
  have huniv : (Finset.univ : Finset (Fin (Fintype.card (Fin 3)))).val =
      {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩} := by
    decide
  rw [huniv] at hroots
  have hsum : d 0 + (d 1 + d 2) =
      hA.eigenvalues₀ ⟨0, by decide⟩ +
        (hA.eigenvalues₀ ⟨1, by decide⟩ + hA.eigenvalues₀ ⟨2, by decide⟩) := by
    have hs := congrArg Multiset.sum hroots
    simpa using hs
  exact ⟨h0, by linarith, h2⟩

/-! ### Discrepancy 1: Factor-1 `thm:davis_kahan_general` (`DMM_paper_v1.tex:673–690`) -/

/-- Unperturbed `2 × 2` symmetric matrix `A = diag(1, 0)`. -/
def errataGeneralA : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![1, 0]

/-- Perturbed `2 × 2` symmetric matrix `Ã = [[1/2, 1/4], [1/4, 1/2]]`. -/
noncomputable def errataGeneralAtilde : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then (1 / 2 : ℝ) else 1 / 4

/-- Top-1 unit eigenvector `U_1 = [1; 0]` of `errataGeneralA`. -/
def errataGeneralU : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ if i = 0 then (1 : ℝ) else 0

/-- Top-1 unit eigenvector `Ũ_1 = [1/√2; 1/√2]` of `errataGeneralAtilde`. -/
noncomputable def errataGeneralUtilde : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun _ _ ↦ (Real.sqrt 2)⁻¹

/-- `errataGeneralA` is Hermitian (symmetric). -/
theorem errataGeneralA_isHermitian : errataGeneralA.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [errataGeneralA]

/-- `errataGeneralAtilde` is Hermitian (symmetric). -/
theorem errataGeneralAtilde_isHermitian : errataGeneralAtilde.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [errataGeneralAtilde]

/-- Sorted eigenvalues `1 > 0` and spectral gap `δ = 1` of `errataGeneralA`. -/
theorem errataGeneralA_eigenvalues :
    errataGeneralA_isHermitian.eigenvalues₀ ⟨0, by decide⟩ = 1 ∧
    errataGeneralA_isHermitian.eigenvalues₀ ⟨1, by decide⟩ = 0 ∧
    spectralGap errataGeneralA_isHermitian 1 = 1 := by
  have hchar : errataGeneralA.charpoly =
      (Polynomial.X - Polynomial.C (1 : ℝ)) * (Polynomial.X - Polynomial.C (0 : ℝ)) := by
    rw [errataGeneralA, Matrix.charpoly_diagonal, Fin.prod_univ_two]
    simp
  obtain ⟨h0, h1⟩ :=
    errata_eigenvalues₀_two_of_charpoly errataGeneralA_isHermitian (by norm_num) hchar
  refine ⟨h0, h1, ?_⟩
  rw [spectralGap_eq errataGeneralA_isHermitian (by decide) (by decide), h0, h1]
  norm_num

/-- Sorted eigenvalues `3/4 > 1/4` of `errataGeneralAtilde`. -/
theorem errataGeneralAtilde_eigenvalues :
    errataGeneralAtilde_isHermitian.eigenvalues₀ ⟨0, by decide⟩ = 3 / 4 ∧
    errataGeneralAtilde_isHermitian.eigenvalues₀ ⟨1, by decide⟩ = 1 / 4 := by
  have hchar : errataGeneralAtilde.charpoly =
      (Polynomial.X - Polynomial.C (3 / 4 : ℝ)) * (Polynomial.X - Polynomial.C (1 / 4 : ℝ)) := by
    have htr : errataGeneralAtilde.trace = 1 := by
      simp [errataGeneralAtilde, Matrix.trace]
    have hdet : errataGeneralAtilde.det = 3 / 16 := by
      rw [Matrix.det_fin_two]; simp [errataGeneralAtilde]; norm_num
    have hc1 : Polynomial.C (3 / 4 : ℝ) + Polynomial.C (1 / 4 : ℝ) = Polynomial.C 1 := by
      rw [← Polynomial.C_add]; norm_num
    have hc2 : Polynomial.C (3 / 4 : ℝ) * Polynomial.C (1 / 4 : ℝ) = Polynomial.C (3 / 16) := by
      rw [← Polynomial.C_mul]; norm_num
    rw [Matrix.charpoly_fin_two, htr, hdet, ← hc1, ← hc2]
    ring
  exact errata_eigenvalues₀_two_of_charpoly errataGeneralAtilde_isHermitian (by norm_num) hchar

/-- `errataGeneralU` and `errataGeneralUtilde` span the unique top-`1` spectral subspaces of
`errataGeneralA` and `errataGeneralAtilde`. -/
theorem errataGeneral_topSubspaces :
    IsTopSpectralSubspace errataGeneralA errataGeneralA_isHermitian 1 errataGeneralU ∧
    IsTopSpectralSubspace errataGeneralAtilde errataGeneralAtilde_isHermitian 1
      errataGeneralUtilde := by
  have hU_orth : errataGeneralU.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]; ext i j; fin_cases i; fin_cases j
    simp [Matrix.mul_apply, errataGeneralU]
  have hUt_orth : errataGeneralUtilde.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]; ext i j; fin_cases i; fin_cases j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, errataGeneralUtilde, Matrix.of_apply,
      Fin.sum_univ_two, Matrix.one_apply_eq]
    have h2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    field_simp; rw [Real.sq_sqrt (by norm_num)]; norm_num
  have hU_top :
      IsTopSpectralSubspace errataGeneralA errataGeneralA_isHermitian 1 errataGeneralU := by
    refine isTopSpectralSubspace_of_top_eigenvectors errataGeneralA_isHermitian
      (by decide) (by decide) (by rw [errataGeneralA_eigenvalues.2.2]; norm_num) hU_orth ?_
    intro j; fin_cases j
    change errataGeneralA *ᵥ (fun i ↦ errataGeneralU i 0) =
      errataGeneralA_isHermitian.eigenvalues₀ ⟨0, by decide⟩ • (fun i ↦ errataGeneralU i 0)
    rw [errataGeneralA_eigenvalues.1]; ext i
    fin_cases i <;>
      simp [errataGeneralA, errataGeneralU, Matrix.mulVec, dotProduct]
  have hgap_t : 0 < spectralGap errataGeneralAtilde_isHermitian 1 := by
    rw [spectralGap_eq errataGeneralAtilde_isHermitian (by decide) (by decide),
      errataGeneralAtilde_eigenvalues.1, errataGeneralAtilde_eigenvalues.2]
    norm_num
  have hUt_top :
      IsTopSpectralSubspace errataGeneralAtilde errataGeneralAtilde_isHermitian 1
        errataGeneralUtilde := by
    refine isTopSpectralSubspace_of_top_eigenvectors errataGeneralAtilde_isHermitian
      (by decide) (by decide) hgap_t hUt_orth ?_
    intro j; fin_cases j
    change errataGeneralAtilde *ᵥ (fun i ↦ errataGeneralUtilde i 0) =
      errataGeneralAtilde_isHermitian.eigenvalues₀ ⟨0, by decide⟩ •
        (fun i ↦ errataGeneralUtilde i 0)
    rw [errataGeneralAtilde_eigenvalues.1]; ext i
    fin_cases i <;>
      simp [errataGeneralAtilde, errataGeneralUtilde, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two] <;>
      ring
  exact ⟨hU_top, hUt_top⟩

/-- Exact perturbation norm `‖Ã - A‖ = √5 / 4` and principal-angle sine
`sinThetaNorm U Ũ = (√2)⁻¹`. -/
theorem errataGeneral_norms :
    ‖errataGeneralAtilde - errataGeneralA‖ = Real.sqrt 5 / 4 ∧
    sinThetaNorm errataGeneralU errataGeneralUtilde = (Real.sqrt 2)⁻¹ := by
  have hE_herm : (errataGeneralAtilde - errataGeneralA).IsHermitian :=
    errataGeneralAtilde_isHermitian.sub errataGeneralA_isHermitian
  have hE_sq : (errataGeneralAtilde - errataGeneralA) * (errataGeneralAtilde - errataGeneralA) =
      (5 / 16 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, errataGeneralAtilde, errataGeneralA, Fin.sum_univ_two] <;> norm_num
  have hE_norm : ‖errataGeneralAtilde - errataGeneralA‖ = Real.sqrt 5 / 4 := by
    rw [errata_l2_opNorm_eq_sqrt_of_sq_eq_smul_one (by decide) hE_herm (by norm_num) hE_sq,
      Real.sqrt_div (by norm_num), show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  let P := errataGeneralU * errataGeneralUᵀ - errataGeneralUtilde * errataGeneralUtildeᵀ
  have hP_herm : P.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [P, Matrix.mul_apply, errataGeneralU, errataGeneralUtilde]
  have hP_sq : P * P = (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    have h2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [P, Matrix.mul_apply, Matrix.sub_apply, Matrix.transpose_apply,
        errataGeneralU, errataGeneralUtilde, Matrix.of_apply, Fin.sum_univ_two, Fin.isValue,
        ↓reduceIte, one_ne_zero, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] <;>
      · field_simp; rw [Real.sq_sqrt (by norm_num)]; norm_num
  have hsin : sinThetaNorm errataGeneralU errataGeneralUtilde = (Real.sqrt 2)⁻¹ := by
    obtain ⟨hU_top, hUt_top⟩ := errataGeneral_topSubspaces
    rw [sinThetaNorm_eq_l2_opNorm_proj_sub
        ((isTopSpectralSubspace_def _ _ _ _).mp hU_top).1
        ((isTopSpectralSubspace_def _ _ _ _).mp hUt_top).1,
      errata_l2_opNorm_eq_sqrt_of_sq_eq_smul_one (by decide) hP_herm (by norm_num) hP_sq,
      one_div, Real.sqrt_inv]
  exact ⟨hE_norm, hsin⟩

/-- **Disproof of factor-`1` Davis–Kahan bound (`thm:davis_kahan_general`)**:
for `A = errataGeneralA` and `Ã = errataGeneralAtilde` with `r = 1`, `δ = 1 > 0`, and non-orthogonal
top-`1` eigenvectors `U, Ũ`, `‖Ã - A‖ / δ = √5 / 4 < (√2)⁻¹ = sinThetaNorm U Ũ`. -/
theorem not_davis_kahan_general_factor_one :
    0 < spectralGap errataGeneralA_isHermitian 1 ∧
    IsTopSpectralSubspace errataGeneralA errataGeneralA_isHermitian 1 errataGeneralU ∧
    IsTopSpectralSubspace errataGeneralAtilde errataGeneralAtilde_isHermitian 1
      errataGeneralUtilde ∧
    ‖errataGeneralAtilde - errataGeneralA‖ / spectralGap errataGeneralA_isHermitian 1 <
      sinThetaNorm errataGeneralU errataGeneralUtilde := by
  obtain ⟨hU, hUt⟩ := errataGeneral_topSubspaces
  obtain ⟨hE, hsin⟩ := errataGeneral_norms
  refine ⟨by rw [errataGeneralA_eigenvalues.2.2]; norm_num, hU, hUt, ?_⟩
  rw [hE, errataGeneralA_eigenvalues.2.2, div_one, hsin]
  have hsq : (Real.sqrt 5 / 4) ^ 2 < ((Real.sqrt 2)⁻¹) ^ 2 := by
    rw [div_pow, inv_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
    norm_num
  have hpos : 0 < Real.sqrt 5 / 4 + (Real.sqrt 2)⁻¹ := by positivity
  nlinarith

/-! ### Discrepancy 2: Factor-1 `thm:davis_kahan_stability` (`DMM_paper_v1.tex:721–730`) -/

/-- Single binary survey question (`q = 1, m = ![2], d = 2`). -/
abbrev errataStabilityDims : Fin 1 → ℕ := fun _ ↦ 2

/-- Population class-conditional profiles `p_0 = p_1 = (9/25, 16/25)` on `Fin 2`. -/
noncomputable def errataStabilityPopProfiles : Fin 2 → Convexity.StdSimplex ℝ (Fin 2)
  | _ => ⟨Finsupp.equivFunOnFinite.symm ![9 / 25, 16 / 25],
      fun i ↦ by fin_cases i <;> norm_num,
      by rw [Finsupp.sum_fintype _ _ (by simp)]; norm_num [Fin.sum_univ_two]⟩

/-- Empirical class-conditional profiles `pHat_0 = (9/25, 16/25)`, `pHat_1 = (16/25, 9/25)`. -/
noncomputable def errataStabilityEmpProfiles : Fin 2 → Convexity.StdSimplex ℝ (Fin 2)
  | ⟨0, _⟩ => ⟨Finsupp.equivFunOnFinite.symm ![9 / 25, 16 / 25],
      fun i ↦ by fin_cases i <;> norm_num,
      by rw [Finsupp.sum_fintype _ _ (by simp)]; norm_num [Fin.sum_univ_two]⟩
  | ⟨1, _⟩ => ⟨Finsupp.equivFunOnFinite.symm ![16 / 25, 9 / 25],
      fun i ↦ by fin_cases i <;> norm_num,
      by rw [Finsupp.sum_fintype _ _ (by simp)]; norm_num [Fin.sum_univ_two]⟩

/-- Genuine `50`-sample valid survey dataset (`25` samples per class, frequency matrix
`[[9, 16], [16, 9]]`) realizing `errataStabilityEmpProfiles`. -/
def errataStabilityDataset : LabeledDataset (surveyDim errataStabilityDims) 2 where
  size := 50
  features := fun j ↦
    if j.1 < 9 ∨ (25 ≤ j.1 ∧ j.1 < 41) then
      surveyVecOfChoices errataStabilityDims (fun _ ↦ (0 : Fin 2))
    else
      surveyVecOfChoices errataStabilityDims (fun _ ↦ (1 : Fin 2))
  labels := fun j ↦ if j.1 < 25 then 0 else 1

/-- Dominant unit eigenvector `U_★ = [3/5; 4/5]` of
`populationDensityOp errataStabilityPopProfiles`. -/
noncomputable def errataStabilityPopTopEigenvector : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ if i = 0 then (3 / 5 : ℝ) else 4 / 5

/-- Dominant unit eigenvector `Û_★ = [1/√2; 1/√2]` of
`populationDensityOp errataStabilityEmpProfiles`. -/
noncomputable def errataStabilityEmpTopEigenvector : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun _ _ ↦ (Real.sqrt 2)⁻¹

/-- `errataStabilityDataset` is a valid survey dataset with frequency matrix
`[[9, 16], [16, 9]]`, and under `surveyDim errataStabilityDims = 2` both `classNormDensityOp`
and `datasetDensityMatrix` equal `populationDensityOp errataStabilityEmpProfiles`. -/
theorem errataStabilityDataset_valid_and_ops :
    errataStabilityDataset.ValidSurvey errataStabilityDims ∧
    freqMatrix errataStabilityDataset =
      Matrix.of (fun (i : Fin (surveyDim errataStabilityDims)) (y : Fin 2) ↦
        if i.1 = y.1 then (9 : ℝ) else 16) ∧
    Matrix.reindex (finCongr (show surveyDim errataStabilityDims = 2 from rfl))
        (finCongr (show surveyDim errataStabilityDims = 2 from rfl))
        (classNormDensityOp (freqMatrix errataStabilityDataset)) =
      populationDensityOp errataStabilityEmpProfiles ∧
    Matrix.reindex (finCongr (show surveyDim errataStabilityDims = 2 from rfl))
        (finCongr (show surveyDim errataStabilityDims = 2 from rfl))
        (datasetDensityMatrix errataStabilityDataset) =
      populationDensityOp errataStabilityEmpProfiles := by
  have hdim : surveyDim errataStabilityDims = 2 := rfl
  have hvalid : errataStabilityDataset.ValidSurvey errataStabilityDims := fun j ↦ by
    dsimp [errataStabilityDataset]
    split_ifs <;> exact surveyVecOfChoices_mem _ _
  have hF_eq :
      freqMatrix errataStabilityDataset =
        Matrix.of (fun (i : Fin (surveyDim errataStabilityDims)) (y : Fin 2) ↦
          if i.1 = y.1 then (9 : ℝ) else 16) := by
    ext i y
    change freqVector errataStabilityDataset y i = if i.1 = y.1 then 9 else 16
    rw [freqVector_apply]
    have hi : i.1 < 2 := by simpa [hdim] using i.2
    have heq_idx : i = surveyIndexEquiv errataStabilityDims ⟨0, ⟨i.1, hi⟩⟩ := by
      apply Fin.ext
      change i.1 = (finSigmaFinEquiv (⟨0, ⟨i.1, hi⟩⟩ : Σ k : Fin 1, Fin (errataStabilityDims k))).1
      simp
    have hchoice (c : Fin 2) :
        surveyVecOfChoices errataStabilityDims (fun _ ↦ c) i =
          if i.1 = c.1 then (1 : ℝ) else 0 := by
      nth_rw 1 [heq_idx]
      change surveyConcat errataStabilityDims (fun _ ↦ oneHot c)
        (surveyIndexEquiv errataStabilityDims ⟨0, ⟨i.1, hi⟩⟩) = if i.1 = c.1 then 1 else 0
      rw [surveyConcat_apply_equiv, oneHot_apply]
      simp [Fin.ext_iff]
    let pred : Fin 50 → Bool := fun j ↦
      decide (errataStabilityDataset.labels j = y) &&
        if j.1 < 9 ∨ (25 ≤ j.1 ∧ j.1 < 41) then decide (i.1 = 0) else decide (i.1 = 1)
    have hterm :
        (∑ j : Fin 50,
          if errataStabilityDataset.labels j = y then errataStabilityDataset.features j i else 0) =
        ((Finset.univ.filter fun j : Fin 50 ↦ pred j = true).card : ℝ) := by
      rw [← Finset.sum_boole]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp [errataStabilityDataset, pred]
      by_cases hl : (if j.1 < 25 then (0 : Fin 2) else 1) = y
      · by_cases hj : j.1 < 9 ∨ (25 ≤ j.1 ∧ j.1 < 41)
        · simp [hl, hj, hchoice 0]
        · simp [hl, hj, hchoice 1]
      · simp [hl]
    have hsum_eq :
        (∑ j, if errataStabilityDataset.labels j = y then
          errataStabilityDataset.features j i else 0) =
        (∑ j : Fin 50,
          if errataStabilityDataset.labels j = y then errataStabilityDataset.features j i else 0) :=
      rfl
    rw [hsum_eq, hterm]
    dsimp only [pred]
    clear hterm hsum_eq
    rcases i with ⟨iv, hi'⟩
    interval_cases iv <;> fin_cases y
    · have hc : (Finset.univ.filter fun j : Fin 50 ↦
          (decide (errataStabilityDataset.labels j = 0) &&
            if j.1 < 9 ∨ (25 ≤ j.1 ∧ j.1 < 41) then decide ((0 : ℕ) = 0)
            else decide ((0 : ℕ) = 1)) = true).card = 9 := by decide
      dsimp [pred]; rw [hc]; norm_num
    · have hc : (Finset.univ.filter fun j : Fin 50 ↦
          (decide (errataStabilityDataset.labels j = 1) &&
            if j.1 < 9 ∨ (25 ≤ j.1 ∧ j.1 < 41) then decide ((0 : ℕ) = 0)
            else decide ((0 : ℕ) = 1)) = true).card = 16 := by decide
      dsimp [pred]; rw [hc]; norm_num
    · have hc : (Finset.univ.filter fun j : Fin 50 ↦
          (decide (errataStabilityDataset.labels j = 0) &&
            if j.1 < 9 ∨ (25 ≤ j.1 ∧ j.1 < 41) then decide ((1 : ℕ) = 0)
            else decide ((1 : ℕ) = 1)) = true).card = 16 := by decide
      dsimp [pred]; rw [hc]; norm_num
    · have hc : (Finset.univ.filter fun j : Fin 50 ↦
          (decide (errataStabilityDataset.labels j = 1) &&
            if j.1 < 9 ∨ (25 ≤ j.1 ∧ j.1 < 41) then decide ((1 : ℕ) = 0)
            else decide ((1 : ℕ) = 1)) = true).card = 9 := by decide
      dsimp [pred]; rw [hc]; norm_num
  let F2 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i y ↦ if i = y then (9 : ℝ) else 16
  have hF2_nn : ∀ i y, 0 ≤ F2 i y := fun i y ↦ by fin_cases i <;> fin_cases y <;> norm_num [F2]
  have hy2_pos : ∀ y : Fin 2, 0 < classMass F2 y := fun y ↦ by
    fin_cases y <;> norm_num [classMass_def, F2, Fin.sum_univ_two]
  have hprof2 : classProfileSimplex F2 hF2_nn hy2_pos = errataStabilityEmpProfiles := by
    ext y i; fin_cases y <;> fin_cases i <;>
      norm_num [classProfileSimplex_apply, classProfile_apply, classMass_def, F2,
        errataStabilityEmpProfiles, Fin.sum_univ_two]
  have hCN2 : classNormDensityOp F2 = populationDensityOp errataStabilityEmpProfiles := by
    rw [classNormDensityOp_def, amplitudeProfileMatrix_eq_simplexAmplitudeMatrix hF2_nn hy2_pos,
      hprof2, ← simplexDensityOp_eq_densityMatrix, populationDensityOp_def]
  have hbal2 : ∀ y : Fin 2, classMass F2 y = totalMass F2 / (2 : ℝ) := fun y ↦ by
    fin_cases y <;> norm_num [totalMass_def, classMass_def, F2, Fin.sum_univ_two]
  have hD2 : densityMatrix (amplitudeMatrix F2) =
      populationDensityOp errataStabilityEmpProfiles := by
    rw [balanced_equivalence (by decide) hF2_nn hy2_pos hbal2, hCN2]
  have hF_reindex :
      Matrix.reindex (finCongr hdim) (Equiv.refl _) (freqMatrix errataStabilityDataset) = F2 := by
    ext i y; rw [Matrix.reindex_apply, Matrix.submatrix_apply, hF_eq]
    fin_cases i <;> fin_cases y <;> rfl
  have hsum_congr (g : Fin (surveyDim errataStabilityDims) → ℝ) :
      (∑ k, g k) = ∑ k : Fin 2, g ((finCongr hdim).symm k) := by
    rw [← (finCongr hdim).symm.sum_comp]
  have hmass_eq (y : Fin 2) :
      classMass (freqMatrix errataStabilityDataset) y = classMass F2 y := by
    rw [classMass_def, classMass_def, hsum_congr]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← hF_reindex]; rfl
  have hpsi_reindex :
      Matrix.reindex (finCongr hdim) (Equiv.refl _)
        (amplitudeProfileMatrix (freqMatrix errataStabilityDataset)) =
        amplitudeProfileMatrix F2 := by
    ext i y
    change amplitudeProfileMatrix (freqMatrix errataStabilityDataset) ((finCongr hdim).symm i) y =
      amplitudeProfileMatrix F2 i y
    rw [amplitudeProfileMatrix_apply, amplitudeProfileMatrix_apply, classProfile_apply,
      classProfile_apply, hmass_eq y]
    have hf : freqMatrix errataStabilityDataset ((finCongr hdim).symm i) y = F2 i y := by
      rw [← hF_reindex]; rfl
    rw [hf]
  have hX_reindex :
      Matrix.reindex (finCongr hdim) (Equiv.refl _)
        (amplitudeMatrix (freqMatrix errataStabilityDataset)) =
        amplitudeMatrix F2 := by
    ext i y
    change amplitudeMatrix (freqMatrix errataStabilityDataset) ((finCongr hdim).symm i) y =
      amplitudeMatrix F2 i y
    rw [amplitudeMatrix_apply, amplitudeMatrix_apply]
    have hf : freqMatrix errataStabilityDataset ((finCongr hdim).symm i) y = F2 i y := by
      rw [← hF_reindex]; rfl
    rw [hf]
  have hdens_reindex {k : ℕ} (X : Matrix (Fin (surveyDim errataStabilityDims)) (Fin k) ℝ) :
      Matrix.reindex (finCongr hdim) (finCongr hdim) (densityMatrix X) =
        densityMatrix (Matrix.reindex (finCongr hdim) (Equiv.refl _) X) := by
    let Y := Matrix.reindex (finCongr hdim) (Equiv.refl _) X
    have hmul : Matrix.reindex (finCongr hdim) (finCongr hdim) (X * Xᵀ) = Y * Yᵀ := by
      ext i j; simp [Y, Matrix.mul_apply]
    have htr : (X * Xᵀ).trace = (Y * Yᵀ).trace := by
      rw [Matrix.trace, Matrix.trace, hsum_congr]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← hmul]; rfl
    ext i j
    change densityMatrix X ((finCongr hdim).symm i) ((finCongr hdim).symm j) =
      densityMatrix Y i j
    rw [densityMatrix_def, densityMatrix_def, htr, Matrix.smul_apply, Matrix.smul_apply]
    have hm : (X * Xᵀ) ((finCongr hdim).symm i) ((finCongr hdim).symm j) = (Y * Yᵀ) i j := by
      rw [← hmul]; rfl
    rw [hm]
  refine ⟨hvalid, hF_eq, ?_, ?_⟩
  · rw [classNormDensityOp_def, hdens_reindex, hpsi_reindex, ← classNormDensityOp_def, hCN2]
  · rw [datasetDensityMatrix_def, hdens_reindex, hX_reindex, hD2]

/-- Explicit matrix entries of `populationDensityOp errataStabilityPopProfiles` and
`populationDensityOp errataStabilityEmpProfiles`. -/
theorem errataStability_densityOps_eq :
    populationDensityOp errataStabilityPopProfiles =
      Matrix.of (fun (i j : Fin 2) ↦
        if i = 0 ∧ j = 0 then (9 / 25 : ℝ)
        else if i = 1 ∧ j = 1 then 16 / 25
        else 12 / 25) ∧
    populationDensityOp errataStabilityEmpProfiles =
      Matrix.of (fun (i j : Fin 2) ↦
        if i = j then (1 / 2 : ℝ) else 12 / 25) := by
  have h9 : Real.sqrt (9 / 25 : ℝ) = 3 / 5 := by
    rw [show (9 / 25 : ℝ) = (3 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h16 : Real.sqrt (16 / 25 : ℝ) = 4 / 5 := by
    rw [show (16 / 25 : ℝ) = (4 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨?_, ?_⟩
  · ext i j; rw [populationDensityOp_def, simplexDensityOp_apply]
    fin_cases i <;> fin_cases j <;>
      simp [errataStabilityPopProfiles, h9, h16] <;> norm_num
  · ext i j; rw [populationDensityOp_def, simplexDensityOp_apply]
    fin_cases i <;> fin_cases j <;>
      simp [errataStabilityEmpProfiles, h9, h16] <;> norm_num

/-- `errataStabilityPopProfiles` satisfies `PopulationGapAssumption` with spectral gap `δ_1 = 1`,
and `errataStabilityPopTopEigenvector` and `errataStabilityEmpTopEigenvector` span the unique
top-`1` spectral subspaces. -/
theorem errataStability_gap_and_subspaces :
    PopulationGapAssumption errataStabilityPopProfiles 1 ∧
    spectralGap (populationDensityOp_isHermitian errataStabilityPopProfiles) 1 = 1 ∧
    IsTopSpectralSubspace (populationDensityOp errataStabilityPopProfiles)
      (populationDensityOp_isHermitian errataStabilityPopProfiles) 1
      errataStabilityPopTopEigenvector ∧
    IsTopSpectralSubspace (populationDensityOp errataStabilityEmpProfiles)
      (populationDensityOp_isHermitian errataStabilityEmpProfiles) 1
      errataStabilityEmpTopEigenvector := by
  let hPop := populationDensityOp_isHermitian errataStabilityPopProfiles
  let hEmp := populationDensityOp_isHermitian errataStabilityEmpProfiles
  let MPop : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of (fun i j : Fin 2 ↦
      if i = 0 ∧ j = 0 then (9 / 25 : ℝ) else if i = 1 ∧ j = 1 then 16 / 25 else 12 / 25)
  have hPop_char : (populationDensityOp errataStabilityPopProfiles).charpoly =
      (Polynomial.X - Polynomial.C (1 : ℝ)) * (Polynomial.X - Polynomial.C (0 : ℝ)) := by
    have htr : MPop.trace = 1 := by simp [MPop, Matrix.trace]; norm_num
    have hdet : MPop.det = 0 := by rw [Matrix.det_fin_two]; simp [MPop]; norm_num
    rw [errataStability_densityOps_eq.1, show (Matrix.of fun i j : Fin 2 ↦
      if i = 0 ∧ j = 0 then (9 / 25 : ℝ) else if i = 1 ∧ j = 1 then 16 / 25 else 12 / 25) =
      MPop from rfl, Matrix.charpoly_fin_two, htr, hdet]
    simp; ring
  obtain ⟨hPop0, hPop1⟩ := errata_eigenvalues₀_two_of_charpoly hPop (by norm_num) hPop_char
  have hdelta : spectralGap hPop 1 = 1 := by
    rw [spectralGap_eq hPop (by decide) (by decide), hPop0, hPop1]
    norm_num
  have hgap : PopulationGapAssumption errataStabilityPopProfiles 1 :=
    (populationGapAssumption_iff _ _).mpr
      ⟨by decide, by decide, by decide, by decide, by rw [hdelta]; norm_num⟩
  let MEmp : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of (fun i j : Fin 2 ↦ if i = j then (1 / 2 : ℝ) else 12 / 25)
  have hEmp_char : (populationDensityOp errataStabilityEmpProfiles).charpoly =
      (Polynomial.X - Polynomial.C (49 / 50 : ℝ)) * (Polynomial.X - Polynomial.C (1 / 50 : ℝ)) := by
    have htr : MEmp.trace = 1 := by simp [MEmp, Matrix.trace]
    have hdet : MEmp.det = 49 / 2500 := by rw [Matrix.det_fin_two]; simp [MEmp]; norm_num
    have hc1 : Polynomial.C (49 / 50 : ℝ) + Polynomial.C (1 / 50 : ℝ) = Polynomial.C 1 := by
      rw [← Polynomial.C_add]; norm_num
    have hc2 :
        Polynomial.C (49 / 50 : ℝ) * Polynomial.C (1 / 50 : ℝ) = Polynomial.C (49 / 2500) := by
      rw [← Polynomial.C_mul]; norm_num
    rw [errataStability_densityOps_eq.2, show (Matrix.of fun i j : Fin 2 ↦
      if i = j then (1 / 2 : ℝ) else 12 / 25) = MEmp from rfl, Matrix.charpoly_fin_two,
      htr, hdet, ← hc1, ← hc2]
    ring
  obtain ⟨hEmp0, hEmp1⟩ := errata_eigenvalues₀_two_of_charpoly hEmp (by norm_num) hEmp_char
  have hUstar_orth : errataStabilityPopTopEigenvector.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]; ext i j; fin_cases i; fin_cases j
    simp [Matrix.mul_apply, errataStabilityPopTopEigenvector]; norm_num
  have hUhat_orth : errataStabilityEmpTopEigenvector.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]; ext i j; fin_cases i; fin_cases j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, errataStabilityEmpTopEigenvector,
      Matrix.of_apply, Fin.sum_univ_two, Matrix.one_apply_eq]
    have h2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    field_simp; rw [Real.sq_sqrt (by norm_num)]; norm_num
  have hUstar :
      IsTopSpectralSubspace (populationDensityOp errataStabilityPopProfiles) hPop 1
        errataStabilityPopTopEigenvector := by
    refine isTopSpectralSubspace_of_top_eigenvectors hPop (by decide) (by decide)
      (by rw [hdelta]; norm_num) hUstar_orth ?_
    intro j; fin_cases j
    change populationDensityOp errataStabilityPopProfiles *ᵥ
        (fun i ↦ errataStabilityPopTopEigenvector i 0) =
      hPop.eigenvalues₀ ⟨0, by decide⟩ • (fun i ↦ errataStabilityPopTopEigenvector i 0)
    rw [hPop0, errataStability_densityOps_eq.1]; ext i
    fin_cases i <;>
      simp [errataStabilityPopTopEigenvector, Matrix.mulVec, dotProduct] <;>
      norm_num
  have hgap_emp : 0 < spectralGap hEmp 1 := by
    rw [spectralGap_eq hEmp (by decide) (by decide), hEmp0, hEmp1]
    norm_num
  have hUhat :
      IsTopSpectralSubspace (populationDensityOp errataStabilityEmpProfiles) hEmp 1
        errataStabilityEmpTopEigenvector := by
    refine isTopSpectralSubspace_of_top_eigenvectors hEmp (by decide) (by decide)
      hgap_emp hUhat_orth ?_
    intro j; fin_cases j
    change populationDensityOp errataStabilityEmpProfiles *ᵥ
        (fun i ↦ errataStabilityEmpTopEigenvector i 0) =
      hEmp.eigenvalues₀ ⟨0, by decide⟩ • (fun i ↦ errataStabilityEmpTopEigenvector i 0)
    rw [hEmp0, errataStability_densityOps_eq.2]; ext i
    fin_cases i <;>
      simp [errataStabilityEmpTopEigenvector, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
      ring
  exact ⟨hgap, hdelta, hUstar, hUhat⟩

/-- Exact perturbation norm `‖ρHat_★ - ρ_★‖ = 7 / 50` and principal-angle sine
`sinThetaNorm Û_★ U_★ = (5 * √2)⁻¹`. -/
theorem errataStability_norms :
    ‖populationDensityOp errataStabilityEmpProfiles -
        populationDensityOp errataStabilityPopProfiles‖ = 7 / 50 ∧
    sinThetaNorm errataStabilityEmpTopEigenvector errataStabilityPopTopEigenvector =
      (5 * Real.sqrt 2)⁻¹ := by
  have hdiff :
      populationDensityOp errataStabilityEmpProfiles -
        populationDensityOp errataStabilityPopProfiles =
      Matrix.diagonal (![7 / 50, -(7 / 50 : ℝ)] : Fin 2 → ℝ) := by
    rw [errataStability_densityOps_eq.1, errataStability_densityOps_eq.2]
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
  have hdiff_norm :
      ‖populationDensityOp errataStabilityEmpProfiles -
        populationDensityOp errataStabilityPopProfiles‖ = 7 / 50 := by
    rw [hdiff, Matrix.l2_opNorm_diagonal]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ by
      fin_cases i <;> norm_num) ?_
    calc (7 / 50 : ℝ) = ‖(![7 / 50, -(7 / 50 : ℝ)] : Fin 2 → ℝ) 0‖ := by norm_num
      _ ≤ ‖(![7 / 50, -(7 / 50 : ℝ)] : Fin 2 → ℝ)‖ := norm_le_pi_norm _ 0
  let Q := errataStabilityEmpTopEigenvector * errataStabilityEmpTopEigenvectorᵀ -
    errataStabilityPopTopEigenvector * errataStabilityPopTopEigenvectorᵀ
  have hQ_herm : Q.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Q, Matrix.mul_apply, errataStabilityEmpTopEigenvector,
        errataStabilityPopTopEigenvector] <;> ring
  have hQ_sq : Q * Q = (1 / 50 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    have h2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Q, Matrix.mul_apply, Matrix.sub_apply, Matrix.transpose_apply,
        errataStabilityEmpTopEigenvector, errataStabilityPopTopEigenvector, Matrix.of_apply,
        Fin.sum_univ_two, Fin.isValue, ↓reduceIte, one_ne_zero,
        Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] <;>
      · field_simp; rw [Real.sq_sqrt (by norm_num)]; norm_num
  have hsin :
      sinThetaNorm errataStabilityEmpTopEigenvector errataStabilityPopTopEigenvector =
        (5 * Real.sqrt 2)⁻¹ := by
    obtain ⟨_, _, hUstar, hUhat⟩ := errataStability_gap_and_subspaces
    rw [sinThetaNorm_eq_l2_opNorm_proj_sub
        ((isTopSpectralSubspace_def _ _ _ _).mp hUhat).1
        ((isTopSpectralSubspace_def _ _ _ _).mp hUstar).1,
      errata_l2_opNorm_eq_sqrt_of_sq_eq_smul_one (by decide) hQ_herm (by norm_num) hQ_sq,
      one_div, Real.sqrt_inv, show (50 : ℝ) = 5 ^ 2 * 2 by norm_num,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  exact ⟨hdiff_norm, hsin⟩

/-- **Disproof of factor-`1` stability bound (`thm:davis_kahan_stability`)**:
for `p = errataStabilityPopProfiles` (`PopulationGapAssumption p 1`, `δ_1 = 1`) and
`pHat = errataStabilityEmpProfiles`, `‖ρHat_★ - ρ_★‖ / δ_1 = 7 / 50 < (5 * √2)⁻¹ = sinThetaNorm`.
-/
theorem not_davis_kahan_stability_factor_one :
    PopulationGapAssumption errataStabilityPopProfiles 1 ∧
    IsTopSpectralSubspace (populationDensityOp errataStabilityPopProfiles)
      (populationDensityOp_isHermitian errataStabilityPopProfiles) 1
      errataStabilityPopTopEigenvector ∧
    IsTopSpectralSubspace (populationDensityOp errataStabilityEmpProfiles)
      (populationDensityOp_isHermitian errataStabilityEmpProfiles) 1
      errataStabilityEmpTopEigenvector ∧
    ‖populationDensityOp errataStabilityEmpProfiles -
        populationDensityOp errataStabilityPopProfiles‖ /
      spectralGap (populationDensityOp_isHermitian errataStabilityPopProfiles) 1 <
      sinThetaNorm errataStabilityEmpTopEigenvector errataStabilityPopTopEigenvector := by
  obtain ⟨hgap, hdelta, hUstar, hUhat⟩ := errataStability_gap_and_subspaces
  obtain ⟨hdiff, hsin⟩ := errataStability_norms
  refine ⟨hgap, hUstar, hUhat, ?_⟩
  rw [hdiff, hdelta, div_one, hsin]
  have hsq : (7 / 50 : ℝ) ^ 2 < ((5 * Real.sqrt 2)⁻¹) ^ 2 := by
    rw [inv_pow, mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hpos : 0 < 7 / 50 + (5 * Real.sqrt 2)⁻¹ := by positivity
  nlinarith

/-! ### Discrepancy 3: Factor-1 `cor:rho_hat_rho_embedding_equivalence` (`DMM_paper_v1.tex:1166`) -/

/-- Single 3-modality survey question (`q = 1, m = ![3], d = 3`). -/
abbrev errataEquivDims : Fin 1 → ℕ := fun _ ↦ 3

/-- Genuine `25`-sample valid survey dataset (`q = 1, m = ![3], d = 3, k = 5`) with class counts
`(6, 6, 3, 3, 7)` concentrated on modalities `(0, 0, 1, 1, 2)`. -/
def errataEquivDataset : LabeledDataset (surveyDim errataEquivDims) 5 where
  size := 25
  features := fun j ↦
    if j.1 < 12 then surveyVecOfChoices errataEquivDims (fun _ ↦ (0 : Fin 3))
    else if j.1 < 18 then surveyVecOfChoices errataEquivDims (fun _ ↦ (1 : Fin 3))
    else surveyVecOfChoices errataEquivDims (fun _ ↦ (2 : Fin 3))
  labels := fun j ↦
    if j.1 < 6 then 0
    else if j.1 < 12 then 1
    else if j.1 < 15 then 2
    else if j.1 < 18 then 3
    else 4

/-- Frequency matrix `F ∈ ℝ^{3 × 5}` of `errataEquivDataset` on `Fin 3 × Fin 5`. -/
def errataEquivFreqMatrix : Matrix (Fin 3) (Fin 5) ℝ :=
  Matrix.of fun i y ↦
    if i = 0 ∧ (y = 0 ∨ y = 1) then (6 : ℝ)
    else if i = 1 ∧ (y = 2 ∨ y = 3) then 3
    else if i = 2 ∧ y = 4 then 7
    else 0

/-- Top-`2` eigenvector basis `U_CN = [e_0 | e_1] ∈ ℝ^{3 × 2}` of
`classNormDensityOp errataEquivFreqMatrix`. -/
def errataEquivUCN : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i.1 = j.1 then (1 : ℝ) else 0

/-- Top-`2` eigenvector basis `U_D = [e_0 | e_2] ∈ ℝ^{3 × 2}` of
`densityMatrix (amplitudeMatrix errataEquivFreqMatrix)`. -/
def errataEquivUD : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if (j = 0 ∧ i = 0) ∨ (j = 1 ∧ i = 2) then (1 : ℝ) else 0

/-- `errataEquivDataset` satisfies `ValidSurvey` and its `freqMatrix` reindexed along
`surveyDim errataEquivDims = 3` equals `errataEquivFreqMatrix`. -/
theorem errataEquivDataset_valid_and_freqMatrix :
    errataEquivDataset.ValidSurvey errataEquivDims ∧
    Matrix.reindex (finCongr (show surveyDim errataEquivDims = 3 from rfl)) (Equiv.refl _)
        (freqMatrix errataEquivDataset) =
      errataEquivFreqMatrix ∧
    Matrix.reindex (finCongr (show surveyDim errataEquivDims = 3 from rfl))
        (finCongr (show surveyDim errataEquivDims = 3 from rfl))
        (classNormDensityOp (freqMatrix errataEquivDataset)) =
      classNormDensityOp errataEquivFreqMatrix ∧
    Matrix.reindex (finCongr (show surveyDim errataEquivDims = 3 from rfl))
        (finCongr (show surveyDim errataEquivDims = 3 from rfl))
        (datasetDensityMatrix errataEquivDataset) =
      densityMatrix (amplitudeMatrix errataEquivFreqMatrix) := by
  have hdim : surveyDim errataEquivDims = 3 := rfl
  have hvalid : errataEquivDataset.ValidSurvey errataEquivDims := fun j ↦ by
    dsimp [errataEquivDataset]
    split_ifs <;> exact surveyVecOfChoices_mem _ _
  have hF_reindex :
      Matrix.reindex (finCongr hdim) (Equiv.refl _) (freqMatrix errataEquivDataset) =
        errataEquivFreqMatrix := by
    ext i y
    change freqVector errataEquivDataset y ((finCongr hdim).symm i) = errataEquivFreqMatrix i y
    rw [freqVector_apply]
    have heq_idx : (finCongr hdim).symm i = surveyIndexEquiv errataEquivDims ⟨0, i⟩ := by
      apply Fin.ext
      change i.1 = (finSigmaFinEquiv (⟨0, i⟩ : Σ k : Fin 1, Fin (errataEquivDims k))).1
      simp
    have hchoice (c : Fin 3) :
        surveyVecOfChoices errataEquivDims (fun _ ↦ c) ((finCongr hdim).symm i) =
          if i = c then (1 : ℝ) else 0 := by
      rw [heq_idx]
      change surveyConcat errataEquivDims (fun _ ↦ oneHot c)
        (surveyIndexEquiv errataEquivDims ⟨0, i⟩) = if i = c then 1 else 0
      rw [surveyConcat_apply_equiv, oneHot_apply]
    let pred : Fin 25 → Bool := fun j ↦
      decide ((if j.1 < 6 then (0 : Fin 5)
        else if j.1 < 12 then 1
        else if j.1 < 15 then 2
        else if j.1 < 18 then 3
        else 4) = y) &&
        if j.1 < 12 then decide (i = 0)
        else if j.1 < 18 then decide (i = 1)
        else decide (i = 2)
    have hterm :
        (∑ j,
          if errataEquivDataset.labels j = y then
            errataEquivDataset.features j ((finCongr hdim).symm i)
          else 0) =
        ((Finset.univ.filter fun j : Fin 25 ↦ pred j = true).card : ℝ) := by
      change (∑ j : Fin 25,
          if (if j.1 < 6 then (0 : Fin 5)
            else if j.1 < 12 then 1
            else if j.1 < 15 then 2
            else if j.1 < 18 then 3
            else 4) = y then
            (if j.1 < 12 then surveyVecOfChoices errataEquivDims (fun _ ↦ 0)
              else if j.1 < 18 then surveyVecOfChoices errataEquivDims (fun _ ↦ 1)
              else surveyVecOfChoices errataEquivDims (fun _ ↦ 2)) ((finCongr hdim).symm i)
          else 0) = _
      rw [← Finset.sum_boole]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [pred]
      split_ifs <;> first | omega | (
        try rw [hchoice 0]
        try rw [hchoice 1]
        try rw [hchoice 2]
        fin_cases y <;> fin_cases i <;> simp_all)
    rw [hterm]
    fin_cases i <;> fin_cases y <;> (
      dsimp [pred, errataEquivFreqMatrix]
      norm_cast)
  have hsum_congr (g : Fin (surveyDim errataEquivDims) → ℝ) :
      (∑ k, g k) = ∑ k : Fin 3, g ((finCongr hdim).symm k) := by
    rw [← (finCongr hdim).symm.sum_comp]
  have hmass_eq (y : Fin 5) :
      classMass (freqMatrix errataEquivDataset) y = classMass errataEquivFreqMatrix y := by
    rw [classMass_def, classMass_def, hsum_congr]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← hF_reindex]; rfl
  have hpsi_reindex :
      Matrix.reindex (finCongr hdim) (Equiv.refl _)
        (amplitudeProfileMatrix (freqMatrix errataEquivDataset)) =
        amplitudeProfileMatrix errataEquivFreqMatrix := by
    ext i y
    change amplitudeProfileMatrix (freqMatrix errataEquivDataset) ((finCongr hdim).symm i) y =
      amplitudeProfileMatrix errataEquivFreqMatrix i y
    rw [amplitudeProfileMatrix_apply, amplitudeProfileMatrix_apply, classProfile_apply,
      classProfile_apply, hmass_eq y]
    have hf : freqMatrix errataEquivDataset ((finCongr hdim).symm i) y =
        errataEquivFreqMatrix i y := by
      rw [← hF_reindex]; rfl
    rw [hf]
  have hX_reindex :
      Matrix.reindex (finCongr hdim) (Equiv.refl _)
        (amplitudeMatrix (freqMatrix errataEquivDataset)) =
        amplitudeMatrix errataEquivFreqMatrix := by
    ext i y
    change amplitudeMatrix (freqMatrix errataEquivDataset) ((finCongr hdim).symm i) y =
      amplitudeMatrix errataEquivFreqMatrix i y
    rw [amplitudeMatrix_apply, amplitudeMatrix_apply]
    have hf : freqMatrix errataEquivDataset ((finCongr hdim).symm i) y =
        errataEquivFreqMatrix i y := by
      rw [← hF_reindex]; rfl
    rw [hf]
  have hdens_reindex {k : ℕ} (X : Matrix (Fin (surveyDim errataEquivDims)) (Fin k) ℝ) :
      Matrix.reindex (finCongr hdim) (finCongr hdim) (densityMatrix X) =
        densityMatrix (Matrix.reindex (finCongr hdim) (Equiv.refl _) X) := by
    let Y := Matrix.reindex (finCongr hdim) (Equiv.refl _) X
    have hmul : Matrix.reindex (finCongr hdim) (finCongr hdim) (X * Xᵀ) = Y * Yᵀ := by
      ext i j; simp [Y, Matrix.mul_apply]
    have htr : (X * Xᵀ).trace = (Y * Yᵀ).trace := by
      rw [Matrix.trace, Matrix.trace, hsum_congr]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← hmul]; rfl
    ext i j
    change densityMatrix X ((finCongr hdim).symm i) ((finCongr hdim).symm j) =
      densityMatrix Y i j
    rw [densityMatrix_def, densityMatrix_def, htr, Matrix.smul_apply, Matrix.smul_apply]
    have hm : (X * Xᵀ) ((finCongr hdim).symm i) ((finCongr hdim).symm j) = (Y * Yᵀ) i j := by
      rw [← hmul]; rfl
    rw [hm]
  refine ⟨hvalid, hF_reindex, ?_, ?_⟩
  · rw [classNormDensityOp_def, hdens_reindex, hpsi_reindex, ← classNormDensityOp_def]
  · rw [datasetDensityMatrix_def, hdens_reindex, hX_reindex]

/-- Exact diagonal operators `ρ_CN = diag(2/5, 2/5, 1/5)`, `ρ_D = diag(12/25, 6/25, 7/25)`,
imbalance `δ_w = 2/25`, and squared amplitude norm `‖Ψ̂‖² = 2` for `errataEquivFreqMatrix`. -/
theorem errataEquiv_operators :
    classNormDensityOp errataEquivFreqMatrix =
      Matrix.diagonal (![2 / 5, 2 / 5, 1 / 5] : Fin 3 → ℝ) ∧
    densityMatrix (amplitudeMatrix errataEquivFreqMatrix) =
      Matrix.diagonal (![12 / 25, 6 / 25, 7 / 25] : Fin 3 → ℝ) ∧
    classImbalance (classWeights errataEquivFreqMatrix) = 2 / 25 ∧
    ‖amplitudeProfileMatrix errataEquivFreqMatrix‖ ^ 2 = 2 := by
  have hF_nn : ∀ i y, 0 ≤ errataEquivFreqMatrix i y := fun i y ↦ by
    fin_cases i <;> fin_cases y <;> simp [errataEquivFreqMatrix]
  have hy_pos : ∀ y : Fin 5, 0 < classMass errataEquivFreqMatrix y := fun y ↦ by
    fin_cases y <;> simp [classMass_def, errataEquivFreqMatrix]
  have hS : totalMass errataEquivFreqMatrix = 25 := by
    simp [totalMass_def, classMass_def, errataEquivFreqMatrix, Fin.sum_univ_five,
      Fin.sum_univ_three]
    norm_num
  have hPsi :
      amplitudeProfileMatrix errataEquivFreqMatrix =
        Matrix.of (fun (i : Fin 3) (y : Fin 5) ↦
          if (i = 0 ∧ (y = 0 ∨ y = 1)) ∨ (i = 1 ∧ (y = 2 ∨ y = 3)) ∨ (i = 2 ∧ y = 4) then
            (1 : ℝ)
          else 0) := by
    ext i y; rw [amplitudeProfileMatrix_apply, classProfile_apply]
    fin_cases i <;> fin_cases y <;> simp [classMass_def, errataEquivFreqMatrix]
  have hPsi_mul :
      amplitudeProfileMatrix errataEquivFreqMatrix *
        (amplitudeProfileMatrix errataEquivFreqMatrix)ᵀ =
      Matrix.diagonal (![2, 2, 1] : Fin 3 → ℝ) := by
    rw [hPsi]; ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_five] <;> norm_num
  have hCN :
      classNormDensityOp errataEquivFreqMatrix =
        Matrix.diagonal (![2 / 5, 2 / 5, 1 / 5] : Fin 3 → ℝ) := by
    rw [classNormDensityOp_eq_inv_card_smul hF_nn hy_pos, hPsi_mul]
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
  have hD :
      densityMatrix (amplitudeMatrix errataEquivFreqMatrix) =
        Matrix.diagonal (![12 / 25, 6 / 25, 7 / 25] : Fin 3 → ℝ) := by
    rw [densityMatrix_amplitudeMatrix_eq_mul_diagonal_weights hF_nn hy_pos, hPsi]
    ext i j; fin_cases i <;> fin_cases j <;> (
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, classWeights_apply, totalMass_def,
        classMass_def, errataEquivFreqMatrix, Matrix.of_apply, Matrix.transpose_apply,
        Fin.sum_univ_five, Fin.sum_univ_three]
      norm_num)
  have himb : classImbalance (classWeights errataEquivFreqMatrix) = 2 / 25 := by
    rw [classImbalance_eq_sup' (by decide)]
    refine le_antisymm (Finset.sup'_le _ _ fun y _ ↦ ?_) ?_
    · fin_cases y <;> (
        rw [classWeights_apply, hS]
        simp only [classMass_def, errataEquivFreqMatrix, Matrix.of_apply, Fin.sum_univ_three]
        norm_num)
    · have hle : |classWeights errataEquivFreqMatrix 2 - (5 : ℝ)⁻¹| ≤
          Finset.univ.sup' ⟨⟨0, by decide⟩, Finset.mem_univ _⟩
            (fun y ↦ |classWeights errataEquivFreqMatrix y - (5 : ℝ)⁻¹|) :=
        Finset.le_sup' (fun y ↦ |classWeights errataEquivFreqMatrix y - (5 : ℝ)⁻¹|)
          (Finset.mem_univ (2 : Fin 5))
      have hw2 : classWeights errataEquivFreqMatrix 2 = 3 / 25 := by
        rw [classWeights_apply, hS]
        simp only [classMass_def, errataEquivFreqMatrix, Matrix.of_apply, Fin.sum_univ_three]
        norm_num
      have h225 : |(3 / 25 : ℝ) - (5 : ℝ)⁻¹| = 2 / 25 := by norm_num
      rw [hw2, h225] at hle
      exact hle
  have hPsi_norm : ‖amplitudeProfileMatrix errataEquivFreqMatrix‖ ^ 2 = 2 := by
    let Ψ := amplitudeProfileMatrix errataEquivFreqMatrix
    have htr : ‖Ψᵀ‖ = ‖Ψ‖ := by
      rw [show Ψᵀ = Ψᴴ from (Matrix.conjTranspose_eq_transpose_of_trivial _).symm,
        Matrix.l2_opNorm_conjTranspose]
    have hlower : 2 ≤ ‖Ψ‖ ^ 2 := by
      let v₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
      have hv₀ : ‖v₀‖ = 1 := by simp [v₀]
      have hvec : ‖Ψᵀ.toEuclideanLin v₀‖ ^ 2 = 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_five]
        simp [Ψ, hPsi, v₀, Matrix.mulVec, dotProduct]
        norm_num
      have hle : ‖Ψᵀ.toEuclideanLin v₀‖ ≤ ‖Ψ‖ := by
        calc ‖Ψᵀ.toEuclideanLin v₀‖ ≤ ‖Ψᵀ‖ * ‖v₀‖ := Matrix.l2_opNorm_mulVec Ψᵀ v₀
          _ = ‖Ψ‖ := by rw [htr, hv₀, mul_one]
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hle 2
      linarith
    have hupper_norm : ‖Ψ‖ ≤ Real.sqrt 2 := by
      rw [← Matrix.spectralNorm_eq_l2OpNorm, Matrix.spectralNorm_le_iff (Real.sqrt_nonneg 2)]
      intro v
      have hsq_le : ‖Ψ.toEuclideanLin v‖ ^ 2 ≤ (Real.sqrt 2 * ‖v‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
          EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
          Fin.sum_univ_three, Fin.sum_univ_five]
        simp only [errata_mulVec_toEuclideanLin, Ψ, hPsi, Matrix.mulVec, dotProduct,
          Matrix.of_apply, Fin.sum_univ_five, Real.norm_eq_abs, sq_abs]
        norm_num
        nlinarith [sq_nonneg (v.ofLp 0 - v.ofLp 1), sq_nonneg (v.ofLp 2 - v.ofLp 3),
          sq_nonneg (v.ofLp 4)]
      exact (sq_le_sq₀ (norm_nonneg _)
        (mul_nonneg (Real.sqrt_nonneg 2) (norm_nonneg v))).mp hsq_le
    have hle' : ‖amplitudeProfileMatrix errataEquivFreqMatrix‖ ^ 2 ≤ 2 := by
      calc ‖Ψ‖ ^ 2 ≤ (Real.sqrt 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hupper_norm 2
        _ = 2 := Real.sq_sqrt (by norm_num)
    exact le_antisymm hle' hlower
  exact ⟨hCN, hD, himb, hPsi_norm⟩

/-- Spectral gap `δ = 1 / 5 > 0` of `ρ_CN` at `r = 2`, and verification that `errataEquivUCN` and
`errataEquivUD` span the unique top-`2` spectral subspaces of `ρ_CN` and `ρ_D`. -/
theorem errataEquiv_gap_and_subspaces :
    0 < spectralGap (classNormDensityOp_isHermitian errataEquivFreqMatrix) 2 ∧
    spectralGap (classNormDensityOp_isHermitian errataEquivFreqMatrix) 2 = 1 / 5 ∧
    IsTopSpectralSubspace (classNormDensityOp errataEquivFreqMatrix)
      (classNormDensityOp_isHermitian errataEquivFreqMatrix) 2 errataEquivUCN ∧
    IsTopSpectralSubspace (densityMatrix (amplitudeMatrix errataEquivFreqMatrix))
      (densityMatrix_isHermitian _) 2 errataEquivUD := by
  obtain ⟨hCN_eq, hD_eq, _, _⟩ := errataEquiv_operators
  let hCN := classNormDensityOp_isHermitian errataEquivFreqMatrix
  let hD := densityMatrix_isHermitian (amplitudeMatrix errataEquivFreqMatrix)
  have hCN_herm_diag : (Matrix.diagonal (![2 / 5, 2 / 5, 1 / 5] : Fin 3 → ℝ)).IsHermitian :=
    Matrix.isHermitian_diagonal_iff.mpr (fun i ↦ star_trivial _)
  have hCN_eigs : hCN.eigenvalues₀ ⟨0, by decide⟩ = 2 / 5 ∧
      hCN.eigenvalues₀ ⟨1, by decide⟩ = 2 / 5 ∧
      hCN.eigenvalues₀ ⟨2, by decide⟩ = 1 / 5 := by
    have hcongr : ∀ k : Fin (Fintype.card (Fin 3)),
        hCN.eigenvalues₀ k = hCN_herm_diag.eigenvalues₀ k := by
      intro k; congr 1
    simp_rw [hcongr]
    exact errata_eigenvalues₀_diagonal_three (by norm_num) (by norm_num)
  have hdelta : spectralGap hCN 2 = 1 / 5 := by
    rw [spectralGap_eq hCN (by decide) (by decide), hCN_eigs.2.1, hCN_eigs.2.2]; norm_num
  have hD_char : (densityMatrix (amplitudeMatrix errataEquivFreqMatrix)).charpoly =
      (Polynomial.X - Polynomial.C (12 / 25 : ℝ)) *
        (Polynomial.X - Polynomial.C (7 / 25 : ℝ)) *
        (Polynomial.X - Polynomial.C (6 / 25 : ℝ)) := by
    rw [hD_eq, Matrix.charpoly_diagonal, Fin.prod_univ_three]
    simp; ring
  have hD_eigs : hD.eigenvalues₀ ⟨0, by decide⟩ = 12 / 25 ∧
      hD.eigenvalues₀ ⟨1, by decide⟩ = 7 / 25 ∧
      hD.eigenvalues₀ ⟨2, by decide⟩ = 6 / 25 := by
    have hroots : ({(12 / 25 : ℝ), 7 / 25, 6 / 25} : Multiset ℝ) =
        Multiset.map hD.eigenvalues₀ Finset.univ.val := by
      have h1 := hD.roots_charpoly_eq_eigenvalues₀
      have hne01 :
          (Polynomial.X - Polynomial.C (12 / 25 : ℝ)) *
            (Polynomial.X - Polynomial.C (7 / 25 : ℝ)) ≠ 0 :=
        mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)
      rw [hD_char, Polynomial.roots_mul (mul_ne_zero hne01 (Polynomial.X_sub_C_ne_zero _)),
        Polynomial.roots_mul hne01, Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C,
        Polynomial.roots_X_sub_C] at h1
      simpa [Function.comp_def, add_assoc] using h1
    have hmem (i : Fin (Fintype.card (Fin 3))) :
        hD.eigenvalues₀ i ∈ ({(12 / 25 : ℝ), 7 / 25, 6 / 25} : Multiset ℝ) := by
      rw [hroots]; exact Multiset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩
    have hle0 (i : Fin (Fintype.card (Fin 3))) :
        hD.eigenvalues₀ i ≤ 12 / 25 := by
      rcases Multiset.mem_cons.mp (hmem i) with h | hm
      · linarith
      · rcases Multiset.mem_cons.mp hm with h | hm'
        · linarith
        · have h := Multiset.mem_singleton.mp hm'; linarith
    have hge2 (i : Fin (Fintype.card (Fin 3))) :
        6 / 25 ≤ hD.eigenvalues₀ i := by
      rcases Multiset.mem_cons.mp (hmem i) with h | hm
      · linarith
      · rcases Multiset.mem_cons.mp hm with h | hm'
        · linarith
        · have h := Multiset.mem_singleton.mp hm'; linarith
    rcases Multiset.mem_map.mp (hroots ▸ show (12 / 25 : ℝ) ∈
      ({(12 / 25 : ℝ), 7 / 25, 6 / 25} : Multiset ℝ) by simp) with ⟨i₀, -, hi₀⟩
    rcases Multiset.mem_map.mp (hroots ▸ show (6 / 25 : ℝ) ∈
      ({(12 / 25 : ℝ), 7 / 25, 6 / 25} : Multiset ℝ) by simp) with ⟨i₂, -, hi₂⟩
    have h0 : hD.eigenvalues₀ ⟨0, by decide⟩ = 12 / 25 :=
      le_antisymm (hle0 _) (hi₀ ▸ hD.eigenvalues₀_antitone (Fin.zero_le i₀))
    have h2 : hD.eigenvalues₀ ⟨2, by decide⟩ = 6 / 25 :=
      le_antisymm (hi₂ ▸ hD.eigenvalues₀_antitone (Fin.le_last i₂)) (hge2 _)
    have huniv : (Finset.univ : Finset (Fin (Fintype.card (Fin 3)))).val =
        {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩} := by decide
    rw [huniv] at hroots
    have hsum : (12 / 25 : ℝ) + (7 / 25 + 6 / 25) =
        hD.eigenvalues₀ ⟨0, by decide⟩ +
          (hD.eigenvalues₀ ⟨1, by decide⟩ + hD.eigenvalues₀ ⟨2, by decide⟩) := by
      have hs := congrArg Multiset.sum hroots
      simpa using hs
    exact ⟨h0, by linarith, h2⟩
  have hUCN_orth : errataEquivUCN.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]; ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, errataEquivUCN, Fin.sum_univ_three]
  have hUD_orth : errataEquivUD.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]; ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, errataEquivUD]
  have hUCN_top :
      IsTopSpectralSubspace (classNormDensityOp errataEquivFreqMatrix) hCN 2
        errataEquivUCN := by
    refine isTopSpectralSubspace_of_top_eigenvectors hCN (by decide) (by decide)
      (by rw [hdelta]; norm_num) hUCN_orth ?_
    intro j; fin_cases j
    · change classNormDensityOp errataEquivFreqMatrix *ᵥ
          (fun i ↦ errataEquivUCN i 0) =
        hCN.eigenvalues₀ ⟨0, by decide⟩ • (fun i ↦ errataEquivUCN i 0)
      rw [hCN_eigs.1, hCN_eq]; ext i
      fin_cases i <;> simp [errataEquivUCN, Matrix.mulVec, dotProduct]
    · change classNormDensityOp errataEquivFreqMatrix *ᵥ
          (fun i ↦ errataEquivUCN i 1) =
        hCN.eigenvalues₀ ⟨1, by decide⟩ • (fun i ↦ errataEquivUCN i 1)
      rw [hCN_eigs.2.1, hCN_eq]; ext i
      fin_cases i <;> simp [errataEquivUCN, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hgap_D : 0 < spectralGap hD 2 := by
    rw [spectralGap_eq hD (by decide) (by decide), hD_eigs.2.1, hD_eigs.2.2]; norm_num
  have hUD_top :
      IsTopSpectralSubspace (densityMatrix (amplitudeMatrix errataEquivFreqMatrix)) hD 2
        errataEquivUD := by
    refine isTopSpectralSubspace_of_top_eigenvectors hD (by decide) (by decide)
      hgap_D hUD_orth ?_
    intro j; fin_cases j
    · change densityMatrix (amplitudeMatrix errataEquivFreqMatrix) *ᵥ
          (fun i ↦ errataEquivUD i 0) =
        hD.eigenvalues₀ ⟨0, by decide⟩ • (fun i ↦ errataEquivUD i 0)
      rw [hD_eigs.1, hD_eq]; ext i
      fin_cases i <;> simp [errataEquivUD, Matrix.mulVec, dotProduct]
    · change densityMatrix (amplitudeMatrix errataEquivFreqMatrix) *ᵥ
          (fun i ↦ errataEquivUD i 1) =
        hD.eigenvalues₀ ⟨1, by decide⟩ • (fun i ↦ errataEquivUD i 1)
      rw [hD_eigs.2.1, hD_eq]; ext i
      fin_cases i <;> simp [errataEquivUD, Matrix.mulVec, dotProduct]
  exact ⟨by rw [hdelta]; norm_num, hdelta, hUCN_top, hUD_top⟩

/-- **Disproof of factor-`1` embedding equivalence (`cor:rho_hat_rho_embedding_equivalence`)**:
for `F = errataEquivFreqMatrix` (realized by the valid `25`-sample survey dataset
`errataEquivDataset` with `q = 1, m = ![3], d = 3, k = 5, r = 2`), `sinThetaNorm U_D U_CN = 1`,
whereas both `‖ρ_D - ρ_CN‖ / δ = 4 / 5` and `(‖Ψ̂‖² * δ_w) / δ = 4 / 5`. -/
theorem not_rho_hat_rho_embedding_equivalence_factor_one :
    errataEquivDataset.ValidSurvey errataEquivDims ∧
    Matrix.reindex (finCongr (show surveyDim errataEquivDims = 3 from rfl)) (Equiv.refl _)
        (freqMatrix errataEquivDataset) = errataEquivFreqMatrix ∧
    0 < spectralGap (classNormDensityOp_isHermitian errataEquivFreqMatrix) 2 ∧
    IsTopSpectralSubspace (classNormDensityOp errataEquivFreqMatrix)
      (classNormDensityOp_isHermitian errataEquivFreqMatrix) 2 errataEquivUCN ∧
    IsTopSpectralSubspace (densityMatrix (amplitudeMatrix errataEquivFreqMatrix))
      (densityMatrix_isHermitian _) 2 errataEquivUD ∧
    sinThetaNorm errataEquivUD errataEquivUCN = 1 ∧
    ‖densityMatrix (amplitudeMatrix errataEquivFreqMatrix) -
        classNormDensityOp errataEquivFreqMatrix‖ /
      spectralGap (classNormDensityOp_isHermitian errataEquivFreqMatrix) 2 = 4 / 5 ∧
    (‖amplitudeProfileMatrix errataEquivFreqMatrix‖ ^ 2 *
        classImbalance (classWeights errataEquivFreqMatrix)) /
      spectralGap (classNormDensityOp_isHermitian errataEquivFreqMatrix) 2 = 4 / 5 ∧
    ‖densityMatrix (amplitudeMatrix errataEquivFreqMatrix) -
        classNormDensityOp errataEquivFreqMatrix‖ /
      spectralGap (classNormDensityOp_isHermitian errataEquivFreqMatrix) 2 <
      sinThetaNorm errataEquivUD errataEquivUCN ∧
    (‖amplitudeProfileMatrix errataEquivFreqMatrix‖ ^ 2 *
        classImbalance (classWeights errataEquivFreqMatrix)) /
      spectralGap (classNormDensityOp_isHermitian errataEquivFreqMatrix) 2 <
      sinThetaNorm errataEquivUD errataEquivUCN := by
  obtain ⟨hvalid, hFreindex, _, _⟩ := errataEquivDataset_valid_and_freqMatrix
  obtain ⟨hCN_eq, hD_eq, himb, hPsi_sq⟩ := errataEquiv_operators
  obtain ⟨hgap_pos, hdelta, hUCN, hUD⟩ := errataEquiv_gap_and_subspaces
  have hsin : sinThetaNorm errataEquivUD errataEquivUCN = 1 := by
    have hproj :
        errataEquivUD * errataEquivUDᵀ - errataEquivUCN * errataEquivUCNᵀ =
          Matrix.diagonal (![0, -1, 1] : Fin 3 → ℝ) := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, errataEquivUD, errataEquivUCN, Fin.sum_univ_two]
    rw [sinThetaNorm_eq_l2_opNorm_proj_sub
        ((isTopSpectralSubspace_def _ _ _ _).mp hUD).1
        ((isTopSpectralSubspace_def _ _ _ _).mp hUCN).1,
      hproj, Matrix.l2_opNorm_diagonal]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ by
      fin_cases i <;> norm_num) ?_
    calc (1 : ℝ) = ‖(![0, -1, 1] : Fin 3 → ℝ) 2‖ := by norm_num
      _ ≤ ‖(![0, -1, 1] : Fin 3 → ℝ)‖ := norm_le_pi_norm _ 2
  have hdiff_norm :
      ‖densityMatrix (amplitudeMatrix errataEquivFreqMatrix) -
        classNormDensityOp errataEquivFreqMatrix‖ = 4 / 25 := by
    have hdiff :
        densityMatrix (amplitudeMatrix errataEquivFreqMatrix) -
          classNormDensityOp errataEquivFreqMatrix =
        Matrix.diagonal (![2 / 25, -(4 / 25 : ℝ), 2 / 25] : Fin 3 → ℝ) := by
      rw [hD_eq, hCN_eq]; ext i j; fin_cases i <;> fin_cases j <;>
        simp <;> norm_num
    rw [hdiff, Matrix.l2_opNorm_diagonal]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ by
      fin_cases i <;> norm_num) ?_
    calc (4 / 25 : ℝ) = ‖(![2 / 25, -(4 / 25 : ℝ), 2 / 25] : Fin 3 → ℝ) 1‖ := by norm_num
      _ ≤ ‖(![2 / 25, -(4 / 25 : ℝ), 2 / 25] : Fin 3 → ℝ)‖ := norm_le_pi_norm _ 1
  have hb1 :
      ‖densityMatrix (amplitudeMatrix errataEquivFreqMatrix) -
          classNormDensityOp errataEquivFreqMatrix‖ /
        spectralGap (classNormDensityOp_isHermitian errataEquivFreqMatrix) 2 = 4 / 5 := by
    rw [hdiff_norm, hdelta]; norm_num
  have hb2 :
      (‖amplitudeProfileMatrix errataEquivFreqMatrix‖ ^ 2 *
          classImbalance (classWeights errataEquivFreqMatrix)) /
        spectralGap (classNormDensityOp_isHermitian errataEquivFreqMatrix) 2 = 4 / 5 := by
    rw [hPsi_sq, himb, hdelta]; norm_num
  refine ⟨hvalid, hFreindex, hgap_pos, hUCN, hUD, hsin, hb1, hb2, ?_, ?_⟩
  · rw [hb1, hsin]; norm_num
  · rw [hb2, hsin]; norm_num

end ErrataCounterexamples

end Papers.arxiv_2603_01975
