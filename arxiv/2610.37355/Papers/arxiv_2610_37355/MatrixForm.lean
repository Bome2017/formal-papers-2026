module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leandro G. Gomes, "Simultaneous
   diagonalization via congruence: Nondegenerate families of symmetric matrices",
   arXiv:2610.37355 (v1), https://arxiv.org/abs/2610.37355v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_37355.MainTheorem

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Basis-Matrix Formulas, Theorem 1, and Definite Matrix Corollary

This module proves the basis-matrix formulas from Section 2 and the matrix-level main theorem and
corollary from Section 1 of Leandro G. Gomes, *Simultaneous diagonalization via congruence:
Nondegenerate families of symmetric matrices* (`arXiv:2610.37355v1`).

## Main declarations

* `Papers.arxiv_2610_37355.toMatrix_assocOperator_eq_inv_mul`: matrix representation
  `[G_{t₀}(t)]_B = [γ_{t₀}]_B⁻¹ * [γ_t]_B` in any finite basis `B` (Equation 152).
* `Papers.arxiv_2610_37355.toMatrix_assocBilin_eq_mul_inv_mul`: matrix representation
  `[b_{t₀}(s, t)]_B = [γ_s]_B * [γ_{t₀}]_B⁻¹ * [γ_t]_B` in any finite basis `B` (Equation 170).
* `Papers.arxiv_2610_37355.matrixAssocBilin_transpose`,
  `Papers.arxiv_2610_37355.isSymm_matrixAssocBilin_iff_comm`: transpose identity
  `(bᵢⱼ)ᵀ = bⱼᵢ` and symmetry equivalence `bᵢⱼ.IsSymm ↔ bᵢⱼ = bⱼᵢ` for symmetric matrices.
* `Papers.arxiv_2610_37355.simulCongruentDiag_iff_of_linearComb`,
  `Papers.arxiv_2610_37355.simulCongruentDiag_fin_iff`: Theorem 1
  (`\ref{Th:SimultaneousDiagonalizationMatrix}`), characterizing simultaneous diagonalizability via
  congruence of real symmetric matrices `Aᵢ` relative to an invertible linear combination `A₀`
  by (SD1) diagonalizability of `Gᵢ = A₀⁻¹ * Aᵢ` and (SD2) symmetry `bᵢⱼ = bⱼᵢ` of
  `bᵢⱼ = Aᵢ * A₀⁻¹ * Aⱼ`.
* `Papers.arxiv_2610_37355.simulCongruentDiag_iff_of_isDefinite_linearComb`,
  `Papers.arxiv_2610_37355.simulCongruentDiag_fin_iff_of_isDefinite`: Corollary 1
  (`\ref{Cor:SimultaneousDiagonalizationMatrixDefinite}`), showing that when `A₀` is positive or
  negative definite, simultaneous diagonalizability via congruence holds if and only if
  `bᵢⱼ = bⱼᵢ` for all `i, j`.

## Source correspondence

* `Diagonalization.tex` (`arXiv:2610.37355v1`):
  * Section 1 (, lines 103–115):
    `simulCongruentDiag_iff_of_linearComb`, `simulCongruentDiag_fin_iff`.
  * Section 1 (, lines 120–128):
    `simulCongruentDiag_iff_of_isDefinite_linearComb`, `simulCongruentDiag_fin_iff_of_isDefinite`.
  * Section 2 (Equations 152, 170, 185–190): `toMatrix_assocOperator_eq_inv_mul`,
    `toMatrix_assocBilin_eq_mul_inv_mul`, `matrixAssocBilin_transpose`,
    `isSymm_matrixAssocBilin_iff_comm`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_37355

open LinearMap (BilinForm)
open Module Matrix

/-! ### Basis-matrix identities (Equations 152 and 170) -/

section BasisMatrices

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- In any finite basis `b`, the matrix of `G_{t₀}(t)` is `[γ_{t₀}]_b⁻¹ * [γ_t]_b`. -/
theorem toMatrix_assocOperator_eq_inv_mul {ι : Type*} (γ : ι → BilinForm ℝ E) (t₀ : ι)
    (h₀ : (γ t₀).Nondegenerate) (hsym₀ : (γ t₀).IsSymm) (t : ι) (hsymt : (γ t).IsSymm)
    (b : Basis n ℝ E) :
    LinearMap.toMatrix b b (assocOperator γ t₀ h₀ t) =
      (BilinForm.toMatrix b (γ t₀))⁻¹ * BilinForm.toMatrix b (γ t) := by
  have hunit : IsUnit (BilinForm.toMatrix b (γ t₀)) := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    exact (BilinForm.nondegenerate_iff_det_ne_zero b).mp h₀
  have hmul : BilinForm.toMatrix b (γ t₀) * LinearMap.toMatrix b b (assocOperator γ t₀ h₀ t) =
      BilinForm.toMatrix b (γ t) := by
    ext i j
    simp only [Matrix.mul_apply, BilinForm.toMatrix_apply, LinearMap.toMatrix_apply]
    have hsum : (∑ k : n, γ t₀ (b i) (b k) * b.repr (assocOperator γ t₀ h₀ t (b j)) k) =
        γ t₀ (b i) (∑ k : n, b.repr (assocOperator γ t₀ h₀ t (b j)) k • b k) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_smul, smul_eq_mul, mul_comm]
    rw [hsum, b.sum_repr, apply_assocOperator_right γ t₀ h₀ hsym₀, hsymt.eq]
  rw [← hmul, Matrix.nonsing_inv_mul_cancel_left _ _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit)]

/-- In any finite basis `b`, the Gram matrix of `b_{t₀}(s, t)` is
`[γ_s]_b * [γ_{t₀}]_b⁻¹ * [γ_t]_b`. -/
theorem toMatrix_assocBilin_eq_mul_inv_mul {ι : Type*} (γ : ι → BilinForm ℝ E) (t₀ : ι)
    (h₀ : (γ t₀).Nondegenerate) (hsym₀ : (γ t₀).IsSymm) (s t : ι) (hsymt : (γ t).IsSymm)
    (b : Basis n ℝ E) :
    BilinForm.toMatrix b (assocBilin γ t₀ h₀ s t) =
      BilinForm.toMatrix b (γ s) * (BilinForm.toMatrix b (γ t₀))⁻¹ *
        BilinForm.toMatrix b (γ t) := by
  rw [assocBilin_def, BilinForm.toMatrix_compRight,
    toMatrix_assocOperator_eq_inv_mul γ t₀ h₀ hsym₀ t hsymt b, Matrix.mul_assoc]

end BasisMatrices

/-! ### Matrix bridges and transpose identity -/

section MatrixBridges

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- For symmetric matrices `A₀, Aᵢ, Aⱼ`, transposing `bᵢⱼ = Aᵢ * A₀⁻¹ * Aⱼ` yields `bⱼᵢ`. -/
theorem matrixAssocBilin_transpose {A₀ Aᵢ Aⱼ : Matrix n n ℝ}
    (h₀ : A₀.IsSymm) (hi : Aᵢ.IsSymm) (hj : Aⱼ.IsSymm) :
    (matrixAssocBilin A₀ Aᵢ Aⱼ)ᵀ = matrixAssocBilin A₀ Aⱼ Aᵢ := by
  simp only [matrixAssocBilin_def, Matrix.transpose_mul, Matrix.transpose_nonsing_inv,
    h₀.eq, hi.eq, hj.eq, Matrix.mul_assoc]

/-- For symmetric matrices `A₀, Aᵢ, Aⱼ`, the matrix `bᵢⱼ = Aᵢ * A₀⁻¹ * Aⱼ` is symmetric if and
only if `bᵢⱼ = bⱼᵢ`. -/
theorem isSymm_matrixAssocBilin_iff_comm {A₀ Aᵢ Aⱼ : Matrix n n ℝ}
    (h₀ : A₀.IsSymm) (hi : Aᵢ.IsSymm) (hj : Aⱼ.IsSymm) :
    (matrixAssocBilin A₀ Aᵢ Aⱼ).IsSymm ↔
      matrixAssocBilin A₀ Aᵢ Aⱼ = matrixAssocBilin A₀ Aⱼ Aᵢ := by
  rw [Matrix.IsSymm, matrixAssocBilin_transpose h₀ hi hj, eq_comm]

/-- A real square matrix is invertible if and only if its induced bilinear form on `n → ℝ` is
nondegenerate. -/
theorem isUnit_iff_nondegenerate_toBilin' (A : Matrix n n ℝ) :
    IsUnit A ↔ (Matrix.toBilin' A).Nondegenerate := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero,
    BilinForm.nondegenerate_toBilin'_iff_det_ne_zero]

/-- A real square matrix `M` is diagonalizable if and only if `M.toLin'` is a diagonalizable
linear operator on `n → ℝ`. -/
theorem isDiagonalizableMatrix_iff_isDiagonalizableOp (M : Matrix n n ℝ) :
    IsDiagonalizableMatrix M ↔ IsDiagonalizableOp M.toLin' := by
  have heq_card : Fintype.card n = finrank ℝ (n → ℝ) := by simp
  let equiv : n ≃ Fin (finrank ℝ (n → ℝ)) := Fintype.equivFinOfCardEq heq_card
  refine ⟨?_, ?_⟩
  · rintro ⟨P, d, hP, hdiag⟩
    have hP_bij : Function.Bijective P.toLin' := by
      have hunit_lin : IsUnit (Matrix.toLin' P) :=
        (MulEquiv.isUnit_map (LinearMap.toMatrixAlgEquiv' (R := ℝ) (n := n)).toMulEquiv).mp
          (by simpa using hP)
      rwa [← Module.End.isUnit_iff]
    let e : (n → ℝ) ≃ₗ[ℝ] (n → ℝ) := LinearEquiv.ofBijective P.toLin' hP_bij
    let w : Basis n ℝ (n → ℝ) := (Pi.basisFun ℝ n).map e
    let b : Basis (Fin (finrank ℝ (n → ℝ))) ℝ (n → ℝ) := w.reindex equiv
    have hMP : M * P = P * Matrix.diagonal d := by
      rw [← hdiag, ← Matrix.mul_assoc,
        Matrix.mul_nonsing_inv_cancel_left P M ((Matrix.isUnit_iff_isUnit_det P).mp hP)]
    refine ⟨b, fun i ↦ d (equiv.symm i), fun i ↦ ?_⟩
    have hw : M.toLin' (w (equiv.symm i)) = d (equiv.symm i) • w (equiv.symm i) := by
      simp only [w, Basis.map_apply, e, LinearEquiv.ofBijective_apply, Matrix.toLin'_apply]
      rw [Matrix.mulVec_mulVec, hMP, ← Matrix.mulVec_mulVec]
      have hdiag_vec : Matrix.diagonal d *ᵥ (Pi.basisFun ℝ n (equiv.symm i)) =
          d (equiv.symm i) • Pi.basisFun ℝ n (equiv.symm i) := by
        ext r
        simp only [Pi.basisFun_apply, Matrix.mulVec_diagonal, Pi.single_apply, Pi.smul_apply,
          smul_eq_mul]
        split_ifs with h <;> simp [h]
      rw [hdiag_vec, Matrix.mulVec_smul]
    simpa [b] using hw
  · rintro ⟨b, d, hbd⟩
    let w : Basis n ℝ (n → ℝ) := b.reindex equiv.symm
    let P : Matrix n n ℝ := (Pi.basisFun ℝ n).toMatrix w
    have hP : IsUnit P := @isUnit_of_invertible _ _ _ ((Pi.basisFun ℝ n).invertibleToMatrix w)
    refine ⟨P, fun j ↦ d (equiv j), hP, ?_⟩
    have hMP : M * P = P * Matrix.diagonal (fun j ↦ d (equiv j)) := by
      apply (Matrix.toLin' (R := ℝ) (m := n) (n := n)).injective
      ext k
      simp only [Matrix.toLin'_mul, LinearMap.comp_apply, LinearMap.single_apply]
      have hcol : P.toLin' (Pi.single k (1 : ℝ)) = w k := by
        ext r
        simp [P, Matrix.toLin'_apply, Matrix.mulVec_single, Basis.toMatrix_apply]
      have hw_eig : M.toLin' (w k) = d (equiv k) • w k := by
        simpa [w] using hbd (equiv k)
      rw [hcol, hw_eig]
      have hdiag_vec : Matrix.toLin' (Matrix.diagonal (fun j ↦ d (equiv j))) (Pi.single k (1 : ℝ)) =
          d (equiv k) • Pi.single k (1 : ℝ) := by
        ext r
        simp only [Matrix.toLin'_apply, Matrix.mulVec_diagonal, Pi.single_apply, Pi.smul_apply,
          smul_eq_mul]
        split_ifs with h <;> simp [h, mul_comm]
      rw [hdiag_vec, map_smul, hcol]
    rw [Matrix.mul_assoc, hMP,
      Matrix.nonsing_inv_mul_cancel_left P _ ((Matrix.isUnit_iff_isUnit_det P).mp hP)]

/-- A family of real square matrices `A : ι → Matrix n n ℝ` is simultaneously diagonalizable via
congruence if and only if the induced family of bilinear forms `fun i ↦ Matrix.toBilin' (A i)` is
simultaneously diagonalizable. -/
theorem isSimulCongruentDiag_iff_form {ι : Type*} (A : ι → Matrix n n ℝ) :
    IsSimulCongruentDiag A ↔ IsSimulDiagonalizableForm (fun i ↦ Matrix.toBilin' (A i)) := by
  have heq_card : Fintype.card n = finrank ℝ (n → ℝ) := by simp
  let equiv : n ≃ Fin (finrank ℝ (n → ℝ)) := Fintype.equivFinOfCardEq heq_card
  rw [isSimulDiagonalizableForm_iff_toMatrix_isDiag]
  refine ⟨?_, ?_⟩
  · rintro ⟨Q, hQ, hdiag⟩
    have hQ_bij : Function.Bijective Q.toLin' := by
      have hunit_lin : IsUnit (Matrix.toLin' Q) :=
        (MulEquiv.isUnit_map (LinearMap.toMatrixAlgEquiv' (R := ℝ) (n := n)).toMulEquiv).mp
          (by simpa using hQ)
      rwa [← Module.End.isUnit_iff]
    let e : (n → ℝ) ≃ₗ[ℝ] (n → ℝ) := LinearEquiv.ofBijective Q.toLin' hQ_bij
    let w : Basis n ℝ (n → ℝ) := (Pi.basisFun ℝ n).map e
    let b : Basis (Fin (finrank ℝ (n → ℝ))) ℝ (n → ℝ) := w.reindex equiv
    have hQw : (Pi.basisFun ℝ n).toMatrix w = Q := by
      ext r c
      simp [w, e, Basis.toMatrix_apply, Matrix.toLin'_apply, Matrix.mulVec_single]
    refine ⟨b, fun t i j hij ↦ ?_⟩
    have hmat : ((Matrix.toBilin' (A t)).toMatrix b) i j =
        (Qᵀ * A t * Q) (equiv.symm i) (equiv.symm j) := by
      have key := BilinForm.toMatrix_mul_basis_toMatrix (Pi.basisFun ℝ n) w (Matrix.toBilin' (A t))
      rw [hQw, BilinForm.toMatrix_basisFun, BilinForm.toMatrix'_toBilin'] at key
      have hkey := congrFun (congrFun key (equiv.symm i)) (equiv.symm j)
      simpa [b, w, BilinForm.toMatrix_apply] using hkey.symm
    have hgoal : ((Matrix.toBilin' (A t)).toMatrix b) i j = 0 := by
      rw [hmat]
      exact hdiag t (equiv.symm.injective.ne hij)
    exact hgoal
  · rintro ⟨b, hdiag⟩
    let w : Basis n ℝ (n → ℝ) := b.reindex equiv.symm
    let Q : Matrix n n ℝ := (Pi.basisFun ℝ n).toMatrix w
    have hQ : IsUnit Q := @isUnit_of_invertible _ _ _ ((Pi.basisFun ℝ n).invertibleToMatrix w)
    refine ⟨Q, hQ, fun t i j hij ↦ ?_⟩
    have key := BilinForm.toMatrix_mul_basis_toMatrix (Pi.basisFun ℝ n) w (Matrix.toBilin' (A t))
    rw [BilinForm.toMatrix_basisFun, BilinForm.toMatrix'_toBilin'] at key
    have hkey := congrFun (congrFun key i) j
    have hbij : ((Matrix.toBilin' (A t)).toMatrix w) i j = 0 := by
      simpa [w, BilinForm.toMatrix_apply] using hdiag t (equiv.injective.ne hij)
    exact hkey.trans hbij

/-- A real square matrix `A` is positive definite (`Matrix.PosDef`) if and only if `A.toBilin'`
is a positive definite symmetric bilinear form (`IsPosDefForm`). -/
theorem posDef_matrix_iff_isPosDefForm (A : Matrix n n ℝ) :
    A.PosDef ↔ IsPosDefForm (Matrix.toBilin' A) := by
  rw [Matrix.PosDef, isPosDefForm_def, Matrix.IsHermitian,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.isSymm_toBilin'_iff_isSymm]
  refine and_congr Iff.rfl ⟨fun h x hx ↦ ?_, fun h x hx ↦ ?_⟩
  · let f : n →₀ ℝ := Finsupp.equivFunOnFinite.symm x
    have hf : f ≠ 0 := fun h0 ↦ hx (by
      ext i
      simpa [f] using DFunLike.congr_fun h0 i)
    have hpos := h hf
    rw [Matrix.toBilin'_apply]
    simpa [f, Finsupp.sum_fintype] using hpos
  · let v : n → ℝ := Finsupp.equivFunOnFinite x
    have hv : v ≠ 0 := fun h0 ↦ hx (by
      ext i
      simpa [v] using congrFun h0 i)
    have hpos := h v hv
    rw [Matrix.toBilin'_apply] at hpos
    simpa [v, Finsupp.sum_fintype] using hpos

/-- A real square matrix `A` is positive or negative definite if and only if `A.toBilin'` is
definite (`IsDefiniteForm`). -/
theorem definite_matrix_iff_isDefiniteForm (A : Matrix n n ℝ) :
    (A.PosDef ∨ (-A).PosDef) ↔ IsDefiniteForm (Matrix.toBilin' A) := by
  rw [isDefiniteForm_def, isNegDefForm_def, posDef_matrix_iff_isPosDefForm,
    posDef_matrix_iff_isPosDefForm, map_neg]

end MatrixBridges

/-! ### Theorem 1 and Corollary 1 -/

section MatrixMainTheorems

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Given a family of real `n × n` symmetric matrices `A : ι → Matrix n n ℝ` and an invertible
linear combination `A₀ = ∑ i ∈ s, c i • A i`, the matrices `A` are simultaneously diagonalizable
via congruence if and only if:
1. `(SD1)` Each `Gᵢ := A₀⁻¹ * Aᵢ` is a diagonalizable matrix;
2. `(SD2)` For each `i, j`, `bᵢⱼ := Aᵢ * A₀⁻¹ * Aⱼ` satisfies `bᵢⱼ = bⱼᵢ`. -/
theorem simulCongruentDiag_iff_of_linearComb {ι : Type*} (A : ι → Matrix n n ℝ)
    (hsym : ∀ i : ι, (A i).IsSymm) (s : Finset ι) (c : ι → ℝ)
    (hunit : IsUnit (∑ i ∈ s, c i • A i)) :
    IsSimulCongruentDiag A ↔
      (∀ i : ι, IsDiagonalizableMatrix (matrixAssocOp (∑ i ∈ s, c i • A i) (A i))) ∧
      (∀ i j : ι, matrixAssocBilin (∑ i ∈ s, c i • A i) (A i) (A j) =
        matrixAssocBilin (∑ i ∈ s, c i • A i) (A j) (A i)) := by
  set A₀ := ∑ i ∈ s, c i • A i
  have hsym₀ : A₀.IsSymm := by
    unfold Matrix.IsSymm
    simp only [A₀, Matrix.transpose_sum, Matrix.transpose_smul]
    exact Finset.sum_congr rfl fun i _ ↦ congrArg (c i • ·) (hsym i).eq
  let A' : Option ι → Matrix n n ℝ := fun k ↦ match k with | none => A₀ | some i => A i
  have hsym' : ∀ k : Option ι, (A' k).IsSymm := fun k ↦ by
    cases k with
    | none => exact hsym₀
    | some i => exact hsym i
  have hsimul_iff : IsSimulCongruentDiag A ↔ IsSimulCongruentDiag A' := by
    refine ⟨?_, ?_⟩
    · rintro ⟨Q, hQ, hdiag⟩
      refine ⟨Q, hQ, fun k ↦ ?_⟩
      cases k with
      | none =>
        have hsum_eq : Qᵀ * A₀ * Q = ∑ i ∈ s, c i • (Qᵀ * A i * Q) := by
          simp [A₀, Matrix.mul_sum, Matrix.sum_mul]
        rw [hsum_eq]
        intro r c' hrc
        simp [Matrix.sum_apply, hdiag _ hrc]
      | some i => exact hdiag i
    · rintro ⟨Q, hQ, hdiag⟩
      exact ⟨Q, hQ, fun i ↦ hdiag (some i)⟩
  let γ : Option ι → BilinForm ℝ (n → ℝ) := fun k ↦ Matrix.toBilin' (A' k)
  have hsymγ : ∀ k : Option ι, (γ k).IsSymm := fun k ↦
    Matrix.isSymm_toBilin'_iff_isSymm.mpr (hsym' k)
  have h₀ : (γ none).Nondegenerate := (isUnit_iff_nondegenerate_toBilin' A₀).mp hunit
  have hG_mat : ∀ k : Option ι,
      LinearMap.toMatrix' (assocOperator γ none h₀ k) = matrixAssocOp A₀ (A' k) := by
    intro k
    have h := toMatrix_assocOperator_eq_inv_mul γ none h₀ (hsymγ none) k (hsymγ k)
      (Pi.basisFun ℝ n)
    have htoMat : LinearMap.toMatrix' (assocOperator γ none h₀ k) =
        LinearMap.toMatrix (Pi.basisFun ℝ n) (Pi.basisFun ℝ n)
          (assocOperator γ none h₀ k) := by
      ext i j
      simp [LinearMap.toMatrix'_apply]
    rw [htoMat, h]
    simp [γ, BilinForm.toMatrix_basisFun, BilinForm.toMatrix'_toBilin', matrixAssocOp_def, A']
  have hb_mat : ∀ k l : Option ι,
      BilinForm.toMatrix' (assocBilin γ none h₀ k l) = matrixAssocBilin A₀ (A' k) (A' l) := by
    intro k l
    have h := toMatrix_assocBilin_eq_mul_inv_mul γ none h₀ (hsymγ none) k l (hsymγ l)
      (Pi.basisFun ℝ n)
    simpa [γ, BilinForm.toMatrix_basisFun, BilinForm.toMatrix'_toBilin',
      matrixAssocBilin_def] using h
  rw [hsimul_iff, isSimulCongruentDiag_iff_form, simulDiagonalizableForm_iff γ hsymγ none h₀]
  refine ⟨?_, ?_⟩
  · rintro ⟨hSD1, hSD2⟩
    refine ⟨fun i ↦ ?_, fun i j ↦ ?_⟩
    · have h1 := hSD1 (some i)
      rw [isDiagonalizableMatrix_iff_isDiagonalizableOp]
      have hlin : (matrixAssocOp A₀ (A i)).toLin' = assocOperator γ none h₀ (some i) := by
        apply (LinearMap.toMatrix' (R := ℝ) (n := n)).injective
        rw [LinearMap.toMatrix'_toLin', hG_mat (some i)]
      rwa [hlin]
    · have h2 : (BilinForm.toMatrix' (assocBilin γ none h₀ (some i) (some j))).IsSymm :=
        BilinForm.isSymm_toMatrix'_iff_isSymm.mpr (hSD2 (some i) (some j))
      rw [hb_mat (some i) (some j),
        isSymm_matrixAssocBilin_iff_comm hsym₀ (hsym i) (hsym j)] at h2
      exact h2
  · rintro ⟨hSD1, hSD2⟩
    refine ⟨fun k ↦ ?_, fun k l ↦ ?_⟩
    · cases k with
      | none =>
        rw [assocOperator_self]
        let equiv : n ≃ Fin (finrank ℝ (n → ℝ)) := Fintype.equivFinOfCardEq (by simp)
        exact ⟨(Pi.basisFun ℝ n).reindex equiv, fun _ ↦ 1, fun i ↦ by simp⟩
      | some i =>
        have h1 := (isDiagonalizableMatrix_iff_isDiagonalizableOp (matrixAssocOp A₀ (A i))).mp
          (hSD1 i)
        have hlin : (matrixAssocOp A₀ (A i)).toLin' = assocOperator γ none h₀ (some i) := by
          apply (LinearMap.toMatrix' (R := ℝ) (n := n)).injective
          rw [LinearMap.toMatrix'_toLin', hG_mat (some i)]
        rwa [← hlin]
    · rw [← BilinForm.isSymm_toMatrix'_iff_isSymm, hb_mat k l,
        isSymm_matrixAssocBilin_iff_comm hsym₀ (hsym' k) (hsym' l)]
      cases k with
      | none =>
        cases l with
        | none => rfl
        | some j =>
          simp only [A', matrixAssocBilin_def]
          rw [Matrix.mul_nonsing_inv A₀ ((Matrix.isUnit_iff_isUnit_det _).mp hunit), one_mul,
            Matrix.mul_assoc,
            Matrix.nonsing_inv_mul A₀ ((Matrix.isUnit_iff_isUnit_det _).mp hunit), mul_one]
      | some i =>
        cases l with
        | none =>
          simp only [A', matrixAssocBilin_def]
          rw [Matrix.mul_assoc,
            Matrix.nonsing_inv_mul A₀ ((Matrix.isUnit_iff_isUnit_det _).mp hunit), mul_one,
            Matrix.mul_nonsing_inv A₀ ((Matrix.isUnit_iff_isUnit_det _).mp hunit), one_mul]
        | some j => exact hSD2 i j

/-- Finite-family specialization of simultaneous congruence diagonalization for `m` symmetric
matrices `A : Fin m → Matrix n n ℝ` with an invertible linear combination
`A₀ = ∑ i : Fin m, c i • A i`. -/
theorem simulCongruentDiag_fin_iff {m : ℕ} (A : Fin m → Matrix n n ℝ)
    (hsym : ∀ i : Fin m, (A i).IsSymm) (c : Fin m → ℝ)
    (hunit : IsUnit (∑ i : Fin m, c i • A i)) :
    IsSimulCongruentDiag A ↔
      (∀ i : Fin m, IsDiagonalizableMatrix (matrixAssocOp (∑ i : Fin m, c i • A i) (A i))) ∧
      (∀ i j : Fin m, matrixAssocBilin (∑ i : Fin m, c i • A i) (A i) (A j) =
        matrixAssocBilin (∑ i : Fin m, c i • A i) (A j) (A i)) :=
  simulCongruentDiag_iff_of_linearComb A hsym Finset.univ c hunit

/-- If a linear combination `A₀ = ∑ i ∈ s, c i • A i` of real `n × n` symmetric matrices `A` is
positive or negative definite, then `A` is simultaneously diagonalizable via congruence if and
only if `bᵢⱼ = bⱼᵢ` for all `i, j`. -/
theorem simulCongruentDiag_iff_of_isDefinite_linearComb {ι : Type*} (A : ι → Matrix n n ℝ)
    (hsym : ∀ i : ι, (A i).IsSymm) (s : Finset ι) (c : ι → ℝ)
    (hdef : (∑ i ∈ s, c i • A i).PosDef ∨ (-(∑ i ∈ s, c i • A i)).PosDef) :
    IsSimulCongruentDiag A ↔
      ∀ i j : ι, matrixAssocBilin (∑ i ∈ s, c i • A i) (A i) (A j) =
        matrixAssocBilin (∑ i ∈ s, c i • A i) (A j) (A i) := by
  set A₀ := ∑ i ∈ s, c i • A i
  have hunit : IsUnit A₀ := by
    rcases hdef with hpos | hneg
    · exact hpos.isUnit
    · rw [← neg_neg A₀]
      exact hneg.isUnit.neg
  rw [simulCongruentDiag_iff_of_linearComb A hsym s c hunit]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨fun i ↦ ?_, h⟩⟩
  have hsym₀ : A₀.IsSymm := by
    unfold Matrix.IsSymm
    simp only [A₀, Matrix.transpose_sum, Matrix.transpose_smul]
    exact Finset.sum_congr rfl fun j _ ↦ congrArg (c j • ·) (hsym j).eq
  have hdef_form : IsDefiniteForm (Matrix.toBilin' A₀) :=
    (definite_matrix_iff_isDefiniteForm A₀).mp hdef
  have h₀ : (Matrix.toBilin' A₀).Nondegenerate := hdef_form.nondegenerate
  let γ : Bool → BilinForm ℝ (n → ℝ) :=
    fun r ↦ cond r (Matrix.toBilin' (A i)) (Matrix.toBilin' A₀)
  have hop : IsDiagonalizableOp (assocOperator γ false h₀ true) :=
    hdef_form.isDiagonalizableOp_assocOperator γ false h₀ true
      (Matrix.isSymm_toBilin'_iff_isSymm.mpr (hsym i))
  rw [isDiagonalizableMatrix_iff_isDiagonalizableOp]
  have hlin : (matrixAssocOp A₀ (A i)).toLin' = assocOperator γ false h₀ true := by
    apply (LinearMap.toMatrix' (R := ℝ) (n := n)).injective
    have hmat := toMatrix_assocOperator_eq_inv_mul γ false h₀
      (Matrix.isSymm_toBilin'_iff_isSymm.mpr hsym₀) true
      (Matrix.isSymm_toBilin'_iff_isSymm.mpr (hsym i)) (Pi.basisFun ℝ n)
    have htoMat : LinearMap.toMatrix' (assocOperator γ false h₀ true) =
        LinearMap.toMatrix (Pi.basisFun ℝ n) (Pi.basisFun ℝ n)
          (assocOperator γ false h₀ true) := by
      ext r c
      simp [LinearMap.toMatrix'_apply]
    rw [LinearMap.toMatrix'_toLin', htoMat, hmat]
    simp [γ, BilinForm.toMatrix_basisFun, BilinForm.toMatrix'_toBilin', matrixAssocOp_def]
  rwa [hlin]

/-- Finite-family specialization of simultaneous congruence diagonalization for `m` symmetric
matrices `A : Fin m → Matrix n n ℝ` when a linear combination `A₀ = ∑ i : Fin m, c i • A i` is
positive or negative definite. -/
theorem simulCongruentDiag_fin_iff_of_isDefinite {m : ℕ} (A : Fin m → Matrix n n ℝ)
    (hsym : ∀ i : Fin m, (A i).IsSymm) (c : Fin m → ℝ)
    (hdef : (∑ i : Fin m, c i • A i).PosDef ∨ (-(∑ i : Fin m, c i • A i)).PosDef) :
    IsSimulCongruentDiag A ↔
      ∀ i j : Fin m, matrixAssocBilin (∑ i : Fin m, c i • A i) (A i) (A j) =
        matrixAssocBilin (∑ i : Fin m, c i • A i) (A j) (A i) :=
  simulCongruentDiag_iff_of_isDefinite_linearComb A hsym Finset.univ c hdef

end MatrixMainTheorems

end Papers.arxiv_2610_37355
