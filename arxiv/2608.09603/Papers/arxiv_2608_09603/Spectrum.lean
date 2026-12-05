module

public import PaperLib.Analysis.Matrix.RayleighBound
public import PaperLib.NumericalAnalysis.SaddlePoint.Spectral
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Papers.arxiv_2608_09603.Defs

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Spectral Analysis of the Preconditioned Matrix `\mathcal{Q}_{\mathrm{BPT}}⁻¹ \tilde{\mathcal{A}}`

This module formalizes the spectral analysis (Section 3) of `arXiv:2608.09603v1` (Mehdi Makhdomi,
Davod Khojasteh Salkuyeh, and Morad Ahmadnasab, *"A block preconditioner with two parameters for
double saddle point systems in liquid crystal director modeling"*) under standard Lean axioms. All
declarations reside inside `namespace Papers.arxiv_2608_09603`.

Both general unnormalized formulations (for arbitrary full-row-rank `B`) and the liquid-crystal
unit-director normalization `B * Bᵀ = 1` (Section 1) are formalized alongside concrete matrix
counterexamples separating the two regimes and documenting the sign in intermediate display
Eq. (49); see `README.md#formalization-notes`.

## Main declarations

- `dspMatrix_mul_bptQ_inv_eq`, `charpoly_bptPrecondMatrix`,
  `card_le_rootMultiplicity_one_bptPrecondMatrix`, `roots_charpoly_bptPrecondMatrix_complex`,
  `spectrum_bptPrecondMatrix_eq`: block upper-triangular similarity, unit-eigenvalue multiplicity
  `≥ Fintype.card p`, and coincidence of remaining eigenvalues with `bptGamma`.
- `minEigenvalue_transpose_mul_inv_mul_eq_zero`,
  `bptPrecondMatrix_spectrum_pos_and_mem_Ioc_of_maxEigenvalue`,
  `bptPrecondMatrix_spectrum_of_mul_transpose_eq_one`,
  `exists_bptPrecondMatrix_nonreal_eigenvalue_counterexample`: spectral reality, positivity, and
  `(0, 1 + λ_max(Cᵀ D⁻¹ C) / λ_min(A)]` enclosure together with a non-real eigenvalue
  counterexample when `B * Bᵀ ≠ 1`.
- `bptPrecondMatrix_mulVec_vec3_eq_self_iff`,
  `bptPrecondMatrix_mulVec_vec3_eq_self_iff_of_mul_transpose_eq_one`,
  `bptPrecondMatrix_mulVec_vec3_eq_smul_iff_of_ne_one`, `bptPrecondMatrix_eigenpair_ne_one`,
  `bptPrecondMatrix_complex_eigenpair_ne_one`, `exists_th4_case1_not_eigenvector_counterexample`,
  `exists_th4_case1_unnormalized_counterexample`, `exists_th4_eq49_sign_counterexample`:
  complete `μ = 1` and `μ ≠ 1` eigenpair characterizations and counterexamples.

## Source correspondence

- `arXiv:2608.09603v1` (Section 3):
  - Theorem 2 (Eqs. (25)–(26)): `dspMatrix_mul_bptQ_inv_eq`, `charpoly_bptPrecondMatrix`,
    `charpoly_bptPrecondMatrix_map_ofReal`, `rootMultiplicity_one_bptPrecondMatrix`,
    `card_le_rootMultiplicity_one_bptPrecondMatrix`,
    `card_le_rootMultiplicity_one_bptPrecondMatrix_complex`,
    `one_mem_spectrum_bptPrecondMatrix`, `one_mem_spectrum_bptPrecondMatrix_complex`,
    `roots_charpoly_bptPrecondMatrix_complex`, `spectrum_bptPrecondMatrix_eq`.
  - Theorem 3 (Eqs. (27)–(40)): `posSemidef_transpose_mul_inv_mul`,
    `hasFullRowRank_of_mul_transpose_eq_one`, `isUnit_bptPrecondMatrix_iff_hasFullRowRank`,
    `minEigenvalue_transpose_mul_inv_mul_eq_zero_of_rank_lt`,
    `minEigenvalue_transpose_mul_inv_mul_eq_zero`,
    `maxEigenvalue_transpose_mul_self_le_one_of_mul_transpose_eq_one`,
    `bptPrecondMatrix_spectrum_pos_and_mem_Ioc_of_maxEigenvalue`,
    `bptPrecondMatrix_spectrum_pos_and_mem_Ioc_of_maxEigenvalue_le_minEigenvalue_sq`,
    `bptPrecondMatrix_spectrum_of_mul_transpose_eq_one`,
    `exists_bptPrecondMatrix_nonreal_eigenvalue_counterexample`.
  - Theorem 4 (Eqs. (41)–(50)): `bptPrecondMatrix_mulVec_vec3_eq_smul_iff_system`,
    `bptPrecondMatrix_mulVec_vec3_eq_self_iff`, `bptPrecondMatrix_mulVec_vec3_eq_self_imp_ker`,
    `bptPrecondMatrix_mulVec_vec3_eq_self_iff_of_mul_transpose_eq_one`,
    `bptPrecondMatrix_mulVec_vec3_eq_smul_iff_of_ne_one`, `bptPrecondMatrix_eigenpair_ne_one`,
    `bptPrecondMatrix_complex_eigenpair_ne_one`, `exists_th4_case1_not_eigenvector_counterexample`,
    `exists_th4_case1_unnormalized_counterexample`, `exists_th4_eq49_sign_counterexample`.
-/

public section
namespace Papers.arxiv_2608_09603
open Matrix Polynomial

/-! ### 1. Block Upper-Triangular Similarity and Multiplicity of Eigenvalue `1` -/

section Theorem2
variable {n m p : Type*} [Fintype n] [Fintype m] [Fintype p]
  [DecidableEq n] [DecidableEq m] [DecidableEq p] {A : Matrix n n ℝ} {D : Matrix p p ℝ} {α β : ℝ}

/-- Right-preconditioned `2 × 2` block upper-triangular identity for `dspMatrix * bptQ⁻¹`. -/
theorem dspMatrix_mul_bptQ_inv_eq (hA : A.PosDef) (hD : D.PosDef)
    (B : Matrix m n ℝ) (C : Matrix p n ℝ) (hα : 0 < α) (hβ : 0 < β) :
    dspMatrix A B C D * (bptQ A B C D α β)⁻¹ =
      fromBlocks (bptGamma A B C D α β) (fromRows (-(Cᵀ * D⁻¹)) 0) 0 (1 : Matrix p p ℝ) := by
  set M : Matrix n n ℝ := bptAugMatrix A B α β
  have hMM := mul_nonsing_inv M (M.isUnit_iff_isUnit_det.mp (posDef_bptAugMatrix hA B hα hβ).isUnit)
  have hDD : D * D⁻¹ = 1 := mul_nonsing_inv D (D.isUnit_iff_isUnit_det.mp hD.isUnit)
  have hAM_inv : (A + (1 / β) • (Bᵀ * B)) * M⁻¹ = 1 - (α • (Bᵀ * B)) * M⁻¹ := by
    have hAM : A + (1 / β) • (Bᵀ * B) = M - α • (Bᵀ * B) := by
      change A + (1 / β) • (Bᵀ * B) = bptAugMatrix A B α β - α • (Bᵀ * B)
      rw [bptAugMatrix_def, add_smul]; abel
    rw [hAM, Matrix.sub_mul, hMM]
  have hzero_cols : (0 : Matrix p (n ⊕ m) ℝ) = fromCols (0 : Matrix p n ℝ) (0 : Matrix p m ℝ) := by
    ext k (i | j) <;> rfl
  rw [bptQ_inv_eq_fromBlocks3 hA hD B C hα hβ, dspMatrix_def, fromBlocks3_mul, hzero_cols,
    bptGamma_def, ← fromBlocks3_def, fromBlocks3_ext_iff]
  refine ⟨?_, ?_, by simp, by simp, by simp [Matrix.mul_smul, Matrix.mul_assoc], by simp,
    ?_, ?_, by simp [hDD]⟩
  · simp only [Matrix.mul_smul, ← Matrix.mul_assoc]
    rw [← smul_mul_assoc, ← Matrix.add_mul, hAM_inv, Matrix.sub_mul]; abel
  · simp only [Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_one, sq]
    have h1 : (1 / β) • (A * (M⁻¹ * Bᵀ)) + (1 / β * (1 / β)) • (Bᵀ * (B * M⁻¹ * Bᵀ)) =
        (1 / β) • (Bᵀ - (α • (Bᵀ * B)) * M⁻¹ * Bᵀ) := by
      rw [mul_smul, ← smul_add]; congr 1
      rw [show A * (M⁻¹ * Bᵀ) + (1 / β) • (Bᵀ * (B * M⁻¹ * Bᵀ)) =
          (A + (1 / β) • (Bᵀ * B)) * M⁻¹ * Bᵀ by
        rw [Matrix.add_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul]
        simp only [Matrix.mul_assoc], hAM_inv, Matrix.sub_mul, Matrix.one_mul]
    rw [← add_sub_assoc, h1, smul_sub, sub_sub_cancel_left, neg_add_eq_sub, ← smul_sub]
    congr 1; rw [Matrix.sub_mul, Matrix.sub_mul]; simp only [Matrix.mul_assoc]; rfl
  · simp only [Matrix.zero_mul, add_zero, Matrix.neg_mul]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hDD, Matrix.one_mul, add_neg_cancel]
  · simp only [Matrix.zero_mul, add_zero, Matrix.neg_mul, Matrix.mul_smul]
    rw [show D * (D⁻¹ * C * M⁻¹ * Bᵀ) = C * M⁻¹ * Bᵀ by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hDD, Matrix.one_mul],
      smul_neg, Matrix.mul_assoc, add_neg_cancel]

/-- Exact characteristic polynomial factorization of `bptPrecondMatrix A B C D α β`. -/
theorem charpoly_bptPrecondMatrix (hA : A.PosDef) (hD : D.PosDef)
    (B : Matrix m n ℝ) (C : Matrix p n ℝ) (hα : 0 < α) (hβ : 0 < β) :
    (bptPrecondMatrix A B C D α β).charpoly =
      (bptGamma A B C D α β).charpoly * (X - 1) ^ Fintype.card p := by
  rw [bptPrecondMatrix_def, Matrix.charpoly_mul_comm, dspMatrix_mul_bptQ_inv_eq hA hD B C hα hβ,
    Matrix.charpoly_fromBlocks_zero₂₁, Matrix.charpoly_one]

/-- Complexified characteristic polynomial factorization of `bptPrecondMatrix A B C D α β`. -/
theorem charpoly_bptPrecondMatrix_map_ofReal (hA : A.PosDef) (hD : D.PosDef)
    (B : Matrix m n ℝ) (C : Matrix p n ℝ) (hα : 0 < α) (hβ : 0 < β) :
    ((bptPrecondMatrix A B C D α β).map Complex.ofReal).charpoly =
      ((bptGamma A B C D α β).map Complex.ofReal).charpoly * (X - 1) ^ Fintype.card p := by
  change ((bptPrecondMatrix A B C D α β).map Complex.ofRealHom).charpoly =
    ((bptGamma A B C D α β).map Complex.ofRealHom).charpoly * (X - 1) ^ Fintype.card p
  rw [Matrix.charpoly_map, charpoly_bptPrecondMatrix hA hD B C hα hβ, Matrix.charpoly_map]; simp

/-- Additive formula for the algebraic multiplicity of `1` in `(bptPrecondMatrix ...).charpoly`. -/
theorem rootMultiplicity_one_bptPrecondMatrix (hA : A.PosDef) (hD : D.PosDef)
    (B : Matrix m n ℝ) (C : Matrix p n ℝ) (hα : 0 < α) (hβ : 0 < β) :
    (bptPrecondMatrix A B C D α β).charpoly.rootMultiplicity 1 =
      (bptGamma A B C D α β).charpoly.rootMultiplicity 1 + Fintype.card p := by
  have hne : (bptGamma A B C D α β).charpoly * (X - 1 : ℝ[X]) ^ Fintype.card p ≠ 0 :=
    mul_ne_zero (Matrix.charpoly_monic _).ne_zero (pow_ne_zero _ (X_sub_C_ne_zero 1))
  rw [charpoly_bptPrecondMatrix hA hD B C hα hβ, Polynomial.rootMultiplicity_mul hne,
    show (X - 1 : ℝ[X]) = X - Polynomial.C 1 by simp, Polynomial.rootMultiplicity_X_sub_C_pow]

/-- The eigenvalue `1` of `bptPrecondMatrix A B C D α β` has multiplicity `≥ card p` over `ℝ`. -/
theorem card_le_rootMultiplicity_one_bptPrecondMatrix (hA : A.PosDef) (hD : D.PosDef)
    (B : Matrix m n ℝ) (C : Matrix p n ℝ) (hα : 0 < α) (hβ : 0 < β) :
    Fintype.card p ≤ (bptPrecondMatrix A B C D α β).charpoly.rootMultiplicity 1 := by
  rw [rootMultiplicity_one_bptPrecondMatrix hA hD B C hα hβ]; exact Nat.le_add_left _ _

/-- Complex algebraic multiplicity `≥ card p` for eigenvalue `1` of `bptPrecondMatrix`. -/
theorem card_le_rootMultiplicity_one_bptPrecondMatrix_complex (hA : A.PosDef) (hD : D.PosDef)
    (B : Matrix m n ℝ) (C : Matrix p n ℝ) (hα : 0 < α) (hβ : 0 < β) :
    Fintype.card p ≤
      ((bptPrecondMatrix A B C D α β).map Complex.ofReal).charpoly.rootMultiplicity 1 := by
  have hne : ((bptGamma A B C D α β).map Complex.ofReal).charpoly *
      (X - 1 : ℂ[X]) ^ Fintype.card p ≠ 0 :=
    mul_ne_zero (Matrix.charpoly_monic _).ne_zero (pow_ne_zero _ (X_sub_C_ne_zero 1))
  rw [charpoly_bptPrecondMatrix_map_ofReal hA hD B C hα hβ, Polynomial.rootMultiplicity_mul hne,
    show (X - 1 : ℂ[X]) = X - Polynomial.C 1 by simp, Polynomial.rootMultiplicity_X_sub_C_pow]
  exact Nat.le_add_left _ _

/-- When `p` is nonempty, `1` belongs to the real spectrum of `bptPrecondMatrix A B C D α β`. -/
theorem one_mem_spectrum_bptPrecondMatrix [Nonempty p] (hA : A.PosDef) (hD : D.PosDef)
    (B : Matrix m n ℝ) (C : Matrix p n ℝ) (hα : 0 < α) (hβ : 0 < β) :
    (1 : ℝ) ∈ spectrum ℝ (bptPrecondMatrix A B C D α β) := by
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def,
    charpoly_bptPrecondMatrix hA hD B C hα hβ]; simp [zero_pow Fintype.card_ne_zero]

/-- When `p` is nonempty, `1` belongs to the complex spectrum of `bptPrecondMatrix`. -/
theorem one_mem_spectrum_bptPrecondMatrix_complex [Nonempty p] (hA : A.PosDef) (hD : D.PosDef)
    (B : Matrix m n ℝ) (C : Matrix p n ℝ) (hα : 0 < α) (hβ : 0 < β) :
    (1 : ℂ) ∈ spectrum ℂ ((bptPrecondMatrix A B C D α β).map Complex.ofReal) := by
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def,
    charpoly_bptPrecondMatrix_map_ofReal hA hD B C hα hβ]; simp [zero_pow Fintype.card_ne_zero]

/-- Multiset decomposition of complex characteristic roots of `bptPrecondMatrix A B C D α β`. -/
theorem roots_charpoly_bptPrecondMatrix_complex (hA : A.PosDef) (hD : D.PosDef)
    (B : Matrix m n ℝ) (C : Matrix p n ℝ) (hα : 0 < α) (hβ : 0 < β) :
    ((bptPrecondMatrix A B C D α β).map Complex.ofReal).charpoly.roots =
      ((bptGamma A B C D α β).map Complex.ofReal).charpoly.roots +
        Multiset.replicate (Fintype.card p) (1 : ℂ) := by
  have hne : ((bptGamma A B C D α β).map Complex.ofReal).charpoly *
      (X - 1 : ℂ[X]) ^ Fintype.card p ≠ 0 :=
    mul_ne_zero (Matrix.charpoly_monic _).ne_zero (pow_ne_zero _ (X_sub_C_ne_zero 1))
  rw [charpoly_bptPrecondMatrix_map_ofReal hA hD B C hα hβ, Polynomial.roots_mul hne,
    Polynomial.roots_pow, show (X - 1 : ℂ[X]) = X - Polynomial.C 1 by simp,
    Polynomial.roots_X_sub_C, Multiset.nsmul_singleton]

/-- Coincidence of complex spectra of `bptPrecondMatrix` and `bptGamma` away from `1`. -/
theorem spectrum_bptPrecondMatrix_eq (hA : A.PosDef) (hD : D.PosDef)
    (B : Matrix m n ℝ) (C : Matrix p n ℝ) (hα : 0 < α) (hβ : 0 < β) :
    spectrum ℂ ((bptPrecondMatrix A B C D α β).map Complex.ofReal) =
      spectrum ℂ ((bptGamma A B C D α β).map Complex.ofReal) ∪
        {μ : ℂ | Nonempty p ∧ μ = 1} := by
  ext μ; simp only [Set.mem_union, Set.mem_ofPred_eq, Matrix.mem_spectrum_iff_isRoot_charpoly,
    Polynomial.IsRoot.def, charpoly_bptPrecondMatrix_map_ofReal hA hD B C hα hβ,
    Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_one, mul_eq_zero]
  by_cases hp : Nonempty p
  · simp [hp, pow_eq_zero_iff (@Fintype.card_ne_zero p _ hp), sub_eq_zero]
  · have : IsEmpty p := not_nonempty_iff.mp hp; simp [hp]
end Theorem2

/-! ### 2. Spectral Bounds and Eigenstructure -/

section SpectralAndEigenstructure
private lemma map_ofReal_mul {α β γ : Type*} [Fintype β] (M : Matrix α β ℝ) (N : Matrix β γ ℝ) :
    M.map Complex.ofReal * N.map Complex.ofReal = (M * N).map Complex.ofReal := by
  ext i k; simp [Matrix.mul_apply]
private lemma map_ofReal_dspMatrix {n m p : Type*} (A : Matrix n n ℝ) (B : Matrix m n ℝ)
    (C : Matrix p n ℝ) (D : Matrix p p ℝ) :
    (dspMatrix A B C D).map Complex.ofReal = dspMatrix (A.map Complex.ofReal)
      (B.map Complex.ofReal) (C.map Complex.ofReal) (D.map Complex.ofReal) := by
  rw [dspMatrix_def, dspMatrix_def, fromBlocks3_map, fromBlocks3_ext_iff]
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, rfl, ?_, ?_⟩ <;> (ext; simp)
private lemma map_ofReal_bptQ {n m p : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix m n ℝ) (C : Matrix p n ℝ) (D : Matrix p p ℝ) (α β : ℝ) :
    (bptQ A B C D α β).map Complex.ofReal = bptQ (A.map Complex.ofReal)
      (B.map Complex.ofReal) (C.map Complex.ofReal) (D.map Complex.ofReal) (α : ℂ) (β : ℂ) := by
  have h11 : (A + α • (Bᵀ * B)).map Complex.ofReal =
      A.map Complex.ofReal + (α : ℂ) • ((B.map Complex.ofReal)ᵀ * B.map Complex.ofReal) := by
    ext i j; simp [Matrix.mul_apply]
  have h22 : (-(β • (1 : Matrix m m ℝ))).map Complex.ofReal = -((β : ℂ) • (1 : Matrix m m ℂ)) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [bptQ_def, bptQ_def, fromBlocks3_map, h11, h22, fromBlocks3_ext_iff]
  refine ⟨rfl, rfl, ?_, rfl, rfl, ?_, rfl, ?_, ?_⟩ <;> (ext; simp)
private lemma posDef_minEigenvalue_pos {I : Type*} [Fintype I] [Nonempty I]
    {A : Matrix I I ℝ} (hA : A.PosDef) : 0 < hA.isHermitian.isSymm.minEigenvalue := by
  obtain ⟨v, hv1, heig⟩ := hA.isHermitian.isSymm.exists_unit_eigenvector_minEigenvalue
  have hpos : 0 < v ⬝ᵥ (A *ᵥ v) := by
    simpa [star_trivial] using hA.dotProduct_mulVec_pos (fun h0 ↦ by simp [h0] at hv1)
  rwa [heig, dotProduct_smul, smul_eq_mul, hv1, mul_one] at hpos
private lemma posSemidef_minEigenvalue_nonneg {I : Type*} [Fintype I] [Nonempty I]
    {M : Matrix I I ℝ} (hM : M.PosSemidef) : 0 ≤ hM.isHermitian.isSymm.minEigenvalue :=
  hM.isHermitian.isSymm.le_minEigenvalue_of_forall_dotProduct_le fun v ↦ by
    rw [zero_mul]; simpa only [star_trivial] using hM.dotProduct_mulVec_nonneg v
private lemma ne_zero_of_isUnit_mulVec_eq_smul {I K : Type*} [Fintype I] [DecidableEq I] [Field K]
    {P : Matrix I I K} (hP : IsUnit P) {u : I → K} (hu : u ≠ 0) {μ : K} (h : P *ᵥ u = μ • u) :
    μ ≠ 0 := by
  rintro rfl; rw [zero_smul] at h; have hmul := congr_arg (P⁻¹ *ᵥ ·) h
  rw [mulVec_mulVec, nonsing_inv_mul _ (P.isUnit_iff_isUnit_det.mp hP), one_mulVec,
    mulVec_zero] at hmul; exact hu hmul
private lemma inv_bptQ_mul_dspMatrix_mulVec_vec3_iff {n m p K : Type*} [Fintype n] [Fintype m]
    [Fintype p] [DecidableEq n] [DecidableEq m] [DecidableEq p] [Field K]
    {A : Matrix n n K} {B : Matrix m n K} {C : Matrix p n K} {D : Matrix p p K} {α β : K}
    (hQ : IsUnit (bptQ A B C D α β)) (μ : K) (x : n → K) (y : m → K) (z : p → K) :
    ((bptQ A B C D α β)⁻¹ * dspMatrix A B C D) *ᵥ vec3 x y z = μ • vec3 x y z ↔
      A *ᵥ x + Bᵀ *ᵥ y + Cᵀ *ᵥ z = μ • (A *ᵥ x + α • (Bᵀ *ᵥ (B *ᵥ x)) + Bᵀ *ᵥ y) ∧
      B *ᵥ x = μ • (B *ᵥ x - β • y) ∧ (1 - μ) • (C *ᵥ x - D *ᵥ z) = 0 := by
  have hQ_det : IsUnit (bptQ A B C D α β).det := (bptQ A B C D α β).isUnit_iff_isUnit_det.mp hQ
  have hgen : ((bptQ A B C D α β)⁻¹ * dspMatrix A B C D) *ᵥ vec3 x y z = μ • vec3 x y z ↔
      dspMatrix A B C D *ᵥ vec3 x y z = μ • (bptQ A B C D α β *ᵥ vec3 x y z) := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hmul := congr_arg (bptQ A B C D α β *ᵥ ·) h
      rwa [mulVec_mulVec, ← Matrix.mul_assoc, mul_nonsing_inv _ hQ_det, Matrix.one_mul,
        mulVec_smul] at hmul
    · have hmul := congr_arg ((bptQ A B C D α β)⁻¹ *ᵥ ·) h
      rwa [mulVec_mulVec, mulVec_smul, mulVec_mulVec, nonsing_inv_mul _ hQ_det,
        one_mulVec] at hmul
  rw [hgen, dspMatrix_mulVec_vec3, bptQ_mulVec_vec3, vec3_smul, vec3_ext_iff]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ by rw [sub_smul, one_smul, sub_eq_zero]
private lemma bpt_system_iff_of_ne_one {n m p K : Type*} [Fintype n] [Fintype m] [Fintype p]
    [DecidableEq p] [Field K]
    {A : Matrix n n K} {B : Matrix m n K} {C : Matrix p n K} {D : Matrix p p K} {α β : K}
    (hD : IsUnit D) (hβ : β ≠ 0) {μ : K} (hμ0 : μ ≠ 0) (hμ1 : μ ≠ 1)
    (x : n → K) (y : m → K) (z : p → K) :
    (A *ᵥ x + Bᵀ *ᵥ y + Cᵀ *ᵥ z = μ • (A *ᵥ x + α • (Bᵀ *ᵥ (B *ᵥ x)) + Bᵀ *ᵥ y) ∧
      B *ᵥ x = μ • (B *ᵥ x - β • y) ∧ (1 - μ) • (C *ᵥ x - D *ᵥ z) = 0) ↔
      y = ((μ - 1) / (β * μ)) • (B *ᵥ x) ∧ z = D⁻¹ *ᵥ (C *ᵥ x) ∧
      ((1 - μ) • A - (((1 + α * β) * μ ^ 2 - 2 * μ + 1) / (β * μ)) • (Bᵀ * B) +
        Cᵀ * D⁻¹ * C) *ᵥ x = 0 := by
  have hD_det : IsUnit D.det := D.isUnit_iff_isUnit_det.mp hD
  have hprim : A *ᵥ x + Bᵀ *ᵥ (((μ - 1) / (β * μ)) • (B *ᵥ x)) + Cᵀ *ᵥ (D⁻¹ *ᵥ (C *ᵥ x)) =
      μ • (A *ᵥ x + α • (Bᵀ *ᵥ (B *ᵥ x)) + Bᵀ *ᵥ (((μ - 1) / (β * μ)) • (B *ᵥ x))) ↔
      ((1 - μ) • A - (((1 + α * β) * μ ^ 2 - 2 * μ + 1) / (β * μ)) • (Bᵀ * B) +
        Cᵀ * D⁻¹ * C) *ᵥ x = 0 := by
    rw [mulVec_smul, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, add_mulVec, sub_mulVec,
      smul_mulVec, smul_mulVec]
    constructor
    · intro h; ext i; have hi := congr_fun h i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hi ⊢
      field_simp [hβ, hμ0] at hi ⊢; linear_combination hi
    · intro h; ext i; have hi := congr_fun h i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hi ⊢
      field_simp [hβ, hμ0] at hi ⊢; linear_combination hi
  refine ⟨fun ⟨heq1, heq2, heq3⟩ ↦ ?_, fun ⟨hy, hz, hprimal⟩ ↦ ?_⟩
  · have hCD := sub_eq_zero.mp ((smul_eq_zero.mp heq3).resolve_left (sub_ne_zero.mpr hμ1.symm))
    have hz : z = D⁻¹ *ᵥ (C *ᵥ x) := by
      simpa [mulVec_mulVec, nonsing_inv_mul D hD_det] using congr_arg (D⁻¹ *ᵥ ·) hCD.symm
    have hlin : (β * μ) • y = (μ - 1) • (B *ᵥ x) := by
      ext j; have hj := congr_fun heq2 j
      simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at hj ⊢; linear_combination hj
    have hy : y = ((μ - 1) / (β * μ)) • (B *ᵥ x) := by
      have h := congr_arg ((β * μ)⁻¹ • ·) hlin
      rwa [smul_smul, inv_mul_cancel₀ (mul_ne_zero hβ hμ0), one_smul, smul_smul,
        ← div_eq_inv_mul] at h
    exact ⟨hy, hz, hprim.mp (by rwa [hy, hz] at heq1)⟩
  · refine ⟨by rw [hy, hz]; exact hprim.mpr hprimal, ?_, ?_⟩
    · rw [hy]; ext j; simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      field_simp [hβ, hμ0]; ring
    · rw [hz, mulVec_mulVec, mul_nonsing_inv D hD_det, one_mulVec, sub_self, smul_zero]
private lemma complex_quad_root_real_and_bound
    {α β a b c : ℝ} (hα : 0 < α) (hβ : 0 < β) (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hdisc_cond : (α / β) * b ^ 2 ≤ (1 / 4) * (a + c) ^ 2) {μ : ℂ} (hμ0 : μ ≠ 0)
    (hmonic : μ ^ 2 - (((β * a + 2 * b + β * c) / (β * a + α * β * b + b) : ℝ) : ℂ) * μ +
      ((b / (β * a + α * β * b + b) : ℝ) : ℂ) = 0) :
    μ.im = 0 ∧ 0 < μ.re ∧ μ.re ≤ 1 + c / a := by
  set P : ℝ := β * a + α * β * b + b; set Q : ℝ := β * a + 2 * b + β * c
  set Δ : ℝ := Q ^ 2 - 4 * P * b
  have hP_pos : 0 < P := by positivity
  have hQ_pos : 0 < Q := by positivity
  have hP_neC : (P : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hP_pos.ne'
  have hquad : (P : ℂ) * μ ^ 2 - (Q : ℂ) * μ + (b : ℂ) = 0 := by
    change μ ^ 2 - ((Q / P : ℝ) : ℂ) * μ + ((b / P : ℝ) : ℂ) = 0 at hmonic
    rw [Complex.ofReal_div, Complex.ofReal_div] at hmonic
    field_simp [hP_neC] at hmonic; linear_combination hmonic
  have hΔ_nonneg : 0 ≤ Δ := by
    have hmul := mul_le_mul_of_nonneg_left hdisc_cond (show 0 ≤ 4 * β ^ 2 by positivity)
    rw [show 4 * β ^ 2 * (α / β * b ^ 2) = 4 * α * β * b ^ 2 by field_simp [hβ.ne']] at hmul
    rw [show Δ = β ^ 2 * (a + c) ^ 2 + 4 * β * b * c - 4 * α * β * b ^ 2 by dsimp [Δ, P, Q]; ring]
    nlinarith [show 0 ≤ 4 * β * b * c by positivity]
  have hfac : (2 * (P : ℂ) * μ - (Q : ℂ) - (Real.sqrt Δ : ℂ)) *
      (2 * (P : ℂ) * μ - (Q : ℂ) + (Real.sqrt Δ : ℂ)) = 0 := by
    have hsqrt : ((Real.sqrt Δ : ℝ) : ℂ) ^ 2 = (Δ : ℂ) := by exact_mod_cast Real.sq_sqrt hΔ_nonneg
    have hsq : (2 * (P : ℂ) * μ - (Q : ℂ)) ^ 2 - ((Real.sqrt Δ : ℝ) : ℂ) ^ 2 = 0 := by
      rw [hsqrt]; push_cast [Δ]; linear_combination 4 * (P : ℂ) * hquad
    linear_combination hsq
  have him : μ.im = 0 := by
    rcases mul_eq_zero.mp hfac with hroot | hroot
    · rw [show μ = (((Q + Real.sqrt Δ) / (2 * P) : ℝ) : ℂ) by
        push_cast; field_simp [hP_neC]; linear_combination hroot, Complex.ofReal_im]
    · rw [show μ = (((Q - Real.sqrt Δ) / (2 * P) : ℝ) : ℂ) by
        push_cast; field_simp [hP_neC]; linear_combination hroot, Complex.ofReal_im]
  set r : ℝ := μ.re; have hμ_re : μ = (r : ℂ) := Complex.ext rfl him
  have hr_ne : r ≠ 0 := fun hr0 ↦ hμ0 (by rw [hμ_re, hr0, Complex.ofReal_zero])
  have hr_quad : P * r ^ 2 - Q * r + b = 0 := by
    have h := congr_arg Complex.re hquad; rw [hμ_re] at h; norm_cast at h
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · have hr_lin : β * r * (a * r - (a + c)) = 0 := by dsimp [P, Q] at hr_quad; linarith
    have har : a * r = a + c := by
      rcases mul_eq_zero.mp hr_lin with hβr | har
      · exact False.elim ((mul_ne_zero hβ.ne' hr_ne) hβr)
      · linarith
    have hr_val : r = 1 + c / a := by field_simp [ha.ne']; linarith
    exact ⟨him, by rw [hr_val]; positivity, by rw [hr_val]⟩
  · have hr_pos : 0 < r := by
      by_contra hnp; nlinarith [lt_of_le_of_ne (le_of_not_gt hnp) hr_ne, sq_nonneg r]
    have hineq : 0 ≤ β * r * ((a + c) - r * (a + α * b)) := by
      have hrew : (r - 1) ^ 2 * b = -(a * β + α * β * b) * r ^ 2 + β * (a + c) * r := by
        dsimp [P, Q] at hr_quad; linarith
      linarith [show 0 ≤ (r - 1) ^ 2 * b by positivity]
    have hr_le : r ≤ (a + c) / (a + α * b) :=
      (le_div_iff₀ (by positivity)).mpr (by nlinarith [mul_pos hβ hr_pos])
    exact ⟨him, hr_pos, hr_le.trans ((one_add_div ha.ne').symm ▸
      div_le_div_of_nonneg_left (by positivity) ha (by linarith [mul_pos hα hb_pos]))⟩

/-- For symmetric positive definite `D`, `Cᵀ * D⁻¹ * C` is positive semidefinite. -/
theorem posSemidef_transpose_mul_inv_mul {n p : Type*} [Finite n] [Fintype p] [DecidableEq p]
    {D : Matrix p p ℝ} (hD : D.PosDef) (C : Matrix p n ℝ) : (Cᵀ * D⁻¹ * C).PosSemidef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    hD.inv.posSemidef.conjTranspose_mul_mul_same C

/-- Any row-orthonormal matrix satisfying `B * Bᵀ = 1` has full row rank. -/
theorem hasFullRowRank_of_mul_transpose_eq_one {n m : Type*} [Fintype n] [Finite m] [DecidableEq m]
    {B : Matrix m n ℝ} (hBBt : B * Bᵀ = 1) : B.HasFullRowRank := by
  cases nonempty_fintype m
  exact hasFullRowRank_iff_surjective_mulVec.mpr fun y ↦
    ⟨Bᵀ *ᵥ y, by rw [mulVec_mulVec, hBBt, one_mulVec]⟩

variable {n m p : Type*} [Fintype n] [Fintype m] [Fintype p]

/-- For SPD `A, D` and `α, β > 0`, `bptPrecondMatrix` is invertible iff `B` has full row rank. -/
theorem isUnit_bptPrecondMatrix_iff_hasFullRowRank [DecidableEq n] [DecidableEq m] [DecidableEq p]
    {A : Matrix n n ℝ} {D : Matrix p p ℝ} (hA : A.PosDef) (hD : D.PosDef)
    (B : Matrix m n ℝ) (C : Matrix p n ℝ) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    IsUnit (bptPrecondMatrix A B C D α β) ↔ B.HasFullRowRank := by
  have hQ : IsUnit (bptQ A B C D α β) := isUnit_bptQ hA hD B C hα hβ
  have hQ_det : IsUnit (bptQ A B C D α β).det := (bptQ A B C D α β).isUnit_iff_isUnit_det.mp hQ
  have hQinv : IsUnit (bptQ A B C D α β)⁻¹ := (Matrix.isUnit_iff_isUnit_det _).mpr
    (IsUnit.of_mul_eq_one _ (by rw [← Matrix.det_mul, nonsing_inv_mul _ hQ_det, det_one]))
  rw [bptPrecondMatrix_def, ← isUnit_dspMatrix_iff_hasFullRowRank hA hD B C]
  refine ⟨fun h ↦ ?_, fun h ↦ hQinv.mul h⟩
  have hmul : IsUnit (bptQ A B C D α β * ((bptQ A B C D α β)⁻¹ * dspMatrix A B C D)) := hQ.mul h
  rwa [← Matrix.mul_assoc, mul_nonsing_inv _ hQ_det, Matrix.one_mul] at hmul

/-- Whenever `n` is nonempty and `C.rank < Fintype.card n`, `λ_min(Cᵀ * D⁻¹ * C) = 0`. -/
theorem minEigenvalue_transpose_mul_inv_mul_eq_zero_of_rank_lt [Nonempty n] [DecidableEq p]
    {D : Matrix p p ℝ} (hD : D.PosDef) {C : Matrix p n ℝ} (hC : C.rank < Fintype.card n) :
    (posSemidef_transpose_mul_inv_mul hD C).isHermitian.isSymm.minEigenvalue = 0 := by
  set hCtDC := posSemidef_transpose_mul_inv_mul hD C
  refine le_antisymm ?_ (posSemidef_minEigenvalue_nonneg hCtDC)
  obtain ⟨x₀, hx₀, hCx₀⟩ := exists_mulVec_eq_zero_of_rank_lt hC
  exact (hCtDC.isHermitian.isSymm.eigenvalue_mem_Icc_of_mulVec_eq_smul hx₀
    (by rw [← mulVec_mulVec, hCx₀, mulVec_zero, zero_smul])).1

/-- Whenever `n` is nonempty and `IsRankDeficient C`, `λ_min(Cᵀ * D⁻¹ * C) = 0`. -/
theorem minEigenvalue_transpose_mul_inv_mul_eq_zero [Nonempty n] [DecidableEq p]
    {D : Matrix p p ℝ} (hD : D.PosDef) {C : Matrix p n ℝ} (hC : IsRankDeficient C) :
    (posSemidef_transpose_mul_inv_mul hD C).isHermitian.isSymm.minEigenvalue = 0 :=
  minEigenvalue_transpose_mul_inv_mul_eq_zero_of_rank_lt hD hC.rank_lt_card_right

/-- Under `B * Bᵀ = 1` on nonempty `n`, `λ_max(Bᵀ * B) ≤ 1`. -/
theorem maxEigenvalue_transpose_mul_self_le_one_of_mul_transpose_eq_one
    [Nonempty n] [DecidableEq m] {B : Matrix m n ℝ} (hBBt : B * Bᵀ = 1) :
    (posSemidef_transpose_mul_self B).isHermitian.isSymm.maxEigenvalue ≤ 1 := by
  set hBtB := posSemidef_transpose_mul_self B
  refine hBtB.isHermitian.isSymm.maxEigenvalue_le_of_forall_le_dotProduct fun x ↦ ?_
  have hidem : (Bᵀ * B) *ᵥ ((Bᵀ * B) *ᵥ x) = (Bᵀ * B) *ᵥ x := by
    rw [mulVec_mulVec, show Bᵀ * B * (Bᵀ * B) = Bᵀ * (B * Bᵀ) * B by simp [Matrix.mul_assoc],
      hBBt, Matrix.mul_one]
  have hproj_norm : ((Bᵀ * B) *ᵥ x) ⬝ᵥ ((Bᵀ * B) *ᵥ x) = x ⬝ᵥ ((Bᵀ * B) *ᵥ x) := by
    rw [hBtB.isHermitian.isSymm.dotProduct_mulVec_comm, hidem, dotProduct_comm]
  have hrem_nonneg : 0 ≤ (x - (Bᵀ * B) *ᵥ x) ⬝ᵥ (x - (Bᵀ * B) *ᵥ x) := by
    simpa only [star_trivial] using dotProduct_self_star_nonneg (x - (Bᵀ * B) *ᵥ x)
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, hproj_norm,
    dotProduct_comm ((Bᵀ * B) *ᵥ x) x] at hrem_nonneg; linarith

section DecidableBlocks
variable [DecidableEq n] [DecidableEq m] [DecidableEq p]
  {A : Matrix n n ℝ} {D : Matrix p p ℝ} {B : Matrix m n ℝ} {α β : ℝ}
private lemma bptPrecondMatrix_map_ofReal_mulVec_vec3_iff (hA : A.PosDef) (hD : D.PosDef)
    (B : Matrix m n ℝ) (C : Matrix p n ℝ) (hα : 0 < α) (hβ : 0 < β)
    (μ : ℂ) (x : n → ℂ) (y : m → ℂ) (z : p → ℂ) :
    ((bptPrecondMatrix A B C D α β).map Complex.ofReal) *ᵥ vec3 x y z = μ • vec3 x y z ↔
      (A.map Complex.ofReal) *ᵥ x + (B.map Complex.ofReal)ᵀ *ᵥ y + (C.map Complex.ofReal)ᵀ *ᵥ z =
        μ • ((A.map Complex.ofReal) *ᵥ x +
          (α : ℂ) • ((B.map Complex.ofReal)ᵀ *ᵥ ((B.map Complex.ofReal) *ᵥ x)) +
          (B.map Complex.ofReal)ᵀ *ᵥ y) ∧
      (B.map Complex.ofReal) *ᵥ x = μ • ((B.map Complex.ofReal) *ᵥ x - (β : ℂ) • y) ∧
      (1 - μ) • ((C.map Complex.ofReal) *ᵥ x - (D.map Complex.ofReal) *ᵥ z) = 0 := by
  have hQ := isUnit_bptQ hA hD B C hα hβ
  have hQC : IsUnit (bptQ (A.map Complex.ofReal) (B.map Complex.ofReal)
      (C.map Complex.ofReal) (D.map Complex.ofReal) (α : ℂ) (β : ℂ)) := by
    rw [← map_ofReal_bptQ]; exact isUnit_map_ofReal_iff.mpr hQ
  rw [bptPrecondMatrix_def, ← map_ofReal_mul, ← inv_map_ofReal hQ, map_ofReal_bptQ,
    map_ofReal_dspMatrix]
  exact inv_bptQ_mul_dspMatrix_mulVec_vec3_iff hQC μ x y z

/-- **Complex non-unit eigenpair structure and normalized quadratic equation**. -/
theorem bptPrecondMatrix_complex_eigenpair_ne_one (C : Matrix p n ℝ)
    (hA : A.PosDef) (hD : D.PosDef) (hB : B.HasFullRowRank) (hα : 0 < α) (hβ : 0 < β)
    {μ : ℂ} {x : n → ℂ} {y : m → ℂ} {z : p → ℂ} (hu : vec3 x y z ≠ 0)
    (heig : ((bptPrecondMatrix A B C D α β).map Complex.ofReal) *ᵥ vec3 x y z =
      μ • vec3 x y z) (hμ1 : μ ≠ 1) :
    let a := complexQuadForm A x; let b := complexQuadForm (Bᵀ * B) x
    let c := complexQuadForm (Cᵀ * D⁻¹ * C) x
    μ ≠ 0 ∧ x ≠ 0 ∧ y = ((μ - 1) / ((β : ℂ) * μ)) • ((B.map Complex.ofReal) *ᵥ x) ∧
      z = (D.map Complex.ofReal)⁻¹ *ᵥ ((C.map Complex.ofReal) *ᵥ x) ∧
      vec3 x y z = vec3 x (((μ - 1) / ((β : ℂ) * μ)) • ((B.map Complex.ofReal) *ᵥ x))
        ((D.map Complex.ofReal)⁻¹ *ᵥ ((C.map Complex.ofReal) *ᵥ x)) ∧
      (((1 - μ) • A.map Complex.ofReal -
          (((1 + (α : ℂ) * (β : ℂ)) * μ ^ 2 - 2 * μ + 1) / ((β : ℂ) * μ)) •
            ((Bᵀ * B).map Complex.ofReal) +
          (Cᵀ * D⁻¹ * C).map Complex.ofReal) *ᵥ x = 0) ∧
      μ ^ 2 - (((β * a + 2 * b + β * c) / (β * a + α * β * b + b) : ℝ) : ℂ) * μ +
        ((b / (β * a + α * β * b + b) : ℝ) : ℂ) = 0 := by
  have hP_unit := isUnit_map_ofReal_iff.mpr
    ((isUnit_bptPrecondMatrix_iff_hasFullRowRank hA hD B C hα hβ).mpr hB)
  have hμ0 : μ ≠ 0 := ne_zero_of_isUnit_mulVec_eq_smul hP_unit hu heig
  have hβC : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ.ne'
  obtain ⟨hy_eq, hz_eq, hprimal_raw⟩ := (bpt_system_iff_of_ne_one
    (isUnit_map_ofReal_iff.mpr hD.isUnit) hβC hμ0 hμ1 x y z).mp
    ((bptPrecondMatrix_map_ofReal_mulVec_vec3_iff hA hD B C hα hβ μ x y z).mp heig)
  have hCtDC_eq : (C.map Complex.ofReal)ᵀ * (D.map Complex.ofReal)⁻¹ * C.map Complex.ofReal =
      (Cᵀ * D⁻¹ * C).map Complex.ofReal := by
    rw [inv_map_ofReal hD.isUnit, show (C.map Complex.ofReal)ᵀ = Cᵀ.map Complex.ofReal by rfl,
      map_ofReal_mul, map_ofReal_mul]
  rw [show (B.map Complex.ofReal)ᵀ * B.map Complex.ofReal = (Bᵀ * B).map Complex.ofReal from
    map_ofReal_mul Bᵀ B, hCtDC_eq] at hprimal_raw
  have hx_ne : x ≠ 0 := fun hx0 ↦ hu (vec3_eq_zero_iff.mpr
    ⟨hx0, by simp [hy_eq, hx0], by simp [hz_eq, hx0]⟩)
  set a := complexQuadForm A x; set b := complexQuadForm (Bᵀ * B) x
  set c := complexQuadForm (Cᵀ * D⁻¹ * C) x
  set P : ℝ := β * a + α * β * b + b; set Q : ℝ := β * a + 2 * b + β * c
  have ha_pos := hA.complexQuadForm_pos hx_ne
  have hb_nn := (posSemidef_transpose_mul_self B).complexQuadForm_nonneg x
  have hPC_ne : (P : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity : (0 : ℝ) < P).ne'
  have hBtB_sym := (posSemidef_transpose_mul_self B).isHermitian.isSymm
  have hCtDC_sym := (posSemidef_transpose_mul_inv_mul hD C).isHermitian.isSymm
  have hmonic : μ ^ 2 - ((Q / P : ℝ) : ℂ) * μ + ((b / P : ℝ) : ℂ) = 0 := by
    have hdot0 := congr_arg (star x ⬝ᵥ ·) hprimal_raw
    rw [dotProduct_zero, add_mulVec, sub_mulVec, smul_mulVec, smul_mulVec, dotProduct_add,
      dotProduct_sub, dotProduct_smul, dotProduct_smul,
      hA.isHermitian.isSymm.star_dotProduct_map_ofReal_mulVec_eq_ofReal x,
      hBtB_sym.star_dotProduct_map_ofReal_mulVec_eq_ofReal x,
      hCtDC_sym.star_dotProduct_map_ofReal_mulVec_eq_ofReal x] at hdot0
    simp only [smul_eq_mul] at hdot0
    change (1 - μ) * (a : ℂ) -
        (((1 + (α : ℂ) * (β : ℂ)) * μ ^ 2 - 2 * μ + 1) / ((β : ℂ) * μ)) * (b : ℂ) + (c : ℂ) = 0
      at hdot0
    rw [Complex.ofReal_div, Complex.ofReal_div]; field_simp [hβC, hμ0, hPC_ne] at hdot0 ⊢
    dsimp only [P, Q]; push_cast; linear_combination -hdot0
  exact ⟨hμ0, hx_ne, hy_eq, hz_eq, by rw [hy_eq, hz_eq], hprimal_raw, hmonic⟩

/-- **General unnormalized spectral reality, positivity, and upper bound**. -/
theorem bptPrecondMatrix_spectrum_pos_and_mem_Ioc_of_maxEigenvalue [Nonempty n] (C : Matrix p n ℝ)
    (hA : A.PosDef) (hD : D.PosDef) (hB : B.HasFullRowRank) (hα : 0 < α) (hβ : 0 < β)
    (hparam : (α / β) * ((posSemidef_transpose_mul_self B).isHermitian.isSymm.maxEigenvalue) ^ 2 ≤
      (1 / 4) * (hA.isHermitian.isSymm.minEigenvalue +
        (posSemidef_transpose_mul_inv_mul hD C).isHermitian.isSymm.minEigenvalue) ^ 2)
    {μ : ℂ} (hμ : μ ∈ spectrum ℂ ((bptPrecondMatrix A B C D α β).map Complex.ofReal)) :
    μ.im = 0 ∧ μ.re ∈ Set.Ioc 0
      (1 + (posSemidef_transpose_mul_inv_mul hD C).isHermitian.isSymm.maxEigenvalue /
        hA.isHermitian.isSymm.minEigenvalue) := by
  set hBtB := posSemidef_transpose_mul_self B; set hCtDC := posSemidef_transpose_mul_inv_mul hD C
  have hlamA_pos : 0 < hA.isHermitian.isSymm.minEigenvalue := posDef_minEigenvalue_pos hA
  have hlamCtDC_min_nn := posSemidef_minEigenvalue_nonneg hCtDC
  have hlamCtDC_max_nn :=
    hlamCtDC_min_nn.trans hCtDC.isHermitian.isSymm.minEigenvalue_le_maxEigenvalue
  by_cases hμ1 : μ = 1
  · subst hμ1; exact ⟨Complex.one_im, Complex.one_re ▸ zero_lt_one,
      Complex.one_re ▸ le_add_of_nonneg_right (div_nonneg hlamCtDC_max_nn hlamA_pos.le)⟩
  · obtain ⟨u, hu_ne, heig_u⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ
    set x : n → ℂ := fun i ↦ u (Sum.inl (Sum.inl i))
    set y : m → ℂ := fun j ↦ u (Sum.inl (Sum.inr j)); set z : p → ℂ := fun k ↦ u (Sum.inr k)
    rw [← vec3_surjective u] at hu_ne heig_u
    obtain ⟨hμ0, hx_ne, -, -, -, -, hmonic⟩ :=
      bptPrecondMatrix_complex_eigenpair_ne_one C hA hD hB hα hβ hu_ne heig_u hμ1
    set a := complexQuadForm A x; set b := complexQuadForm (Bᵀ * B) x
    set c := complexQuadForm (Cᵀ * D⁻¹ * C) x; set nx := complexNormSq x
    have hnx_pos : 0 < nx := complexNormSq_pos_iff.mpr hx_ne
    have ha_pos := hA.complexQuadForm_pos hx_ne; have hb_nn := hBtB.complexQuadForm_nonneg x
    have hc_nn := hCtDC.complexQuadForm_nonneg x
    have ha_lo := hA.isHermitian.isSymm.minEigenvalue_mul_complexNormSq_le_complexQuadForm x
    have hc_lo := hCtDC.isHermitian.isSymm.minEigenvalue_mul_complexNormSq_le_complexQuadForm x
    have hc_hi := hCtDC.isHermitian.isSymm.complexQuadForm_le_maxEigenvalue_mul_complexNormSq x
    have hb_hi := hBtB.isHermitian.isSymm.complexQuadForm_le_maxEigenvalue_mul_complexNormSq x
    have hdisc_cond : (α / β) * b ^ 2 ≤ (1 / 4) * (a + c) ^ 2 := by
      have hb_sq : b ^ 2 ≤ (hBtB.isHermitian.isSymm.maxEigenvalue) ^ 2 * nx ^ 2 := by
        simpa only [mul_pow] using pow_le_pow_left₀ hb_nn hb_hi 2
      have hac_sq : (hA.isHermitian.isSymm.minEigenvalue +
          hCtDC.isHermitian.isSymm.minEigenvalue) ^ 2 * nx ^ 2 ≤ (a + c) ^ 2 := by
        simpa only [mul_pow] using pow_le_pow_left₀ (by positivity)
          (show (hA.isHermitian.isSymm.minEigenvalue +
            hCtDC.isHermitian.isSymm.minEigenvalue) * nx ≤ a + c by linarith) 2
      have hparam_nx := mul_le_mul_of_nonneg_right hparam (sq_nonneg nx)
      nlinarith [div_pos hα hβ]
    obtain ⟨him, hre_pos, hre_le⟩ :=
      complex_quad_root_real_and_bound hα hβ ha_pos hb_nn hc_nn hdisc_cond hμ0 hmonic
    have hca_le : c / a ≤
        hCtDC.isHermitian.isSymm.maxEigenvalue / hA.isHermitian.isSymm.minEigenvalue := by
      rw [show c / a = (c / nx) / (a / nx) by field_simp [hnx_pos.ne']]
      exact div_le_div₀ hlamCtDC_max_nn ((div_le_iff₀ hnx_pos).mpr hc_hi) hlamA_pos
        ((le_div_iff₀ hnx_pos).mpr ha_lo)
    exact ⟨him, hre_pos, hre_le.trans (add_le_add_right hca_le 1)⟩

/-- Simplified unnormalized spectral bound under `(α / β) * λ_max(Bᵀ B) ^ 2 ≤ λ_min(A) ^ 2 / 4`. -/
theorem bptPrecondMatrix_spectrum_pos_and_mem_Ioc_of_maxEigenvalue_le_minEigenvalue_sq
    [Nonempty n] (C : Matrix p n ℝ) (hA : A.PosDef) (hD : D.PosDef) (hB : B.HasFullRowRank)
    (hα : 0 < α) (hβ : 0 < β)
    (hparam : (α / β) * ((posSemidef_transpose_mul_self B).isHermitian.isSymm.maxEigenvalue) ^ 2 ≤
      (1 / 4) * (hA.isHermitian.isSymm.minEigenvalue) ^ 2)
    {μ : ℂ} (hμ : μ ∈ spectrum ℂ ((bptPrecondMatrix A B C D α β).map Complex.ofReal)) :
    μ.im = 0 ∧ μ.re ∈ Set.Ioc 0
      (1 + (posSemidef_transpose_mul_inv_mul hD C).isHermitian.isSymm.maxEigenvalue /
        hA.isHermitian.isSymm.minEigenvalue) := by
  set hCtDC := posSemidef_transpose_mul_inv_mul hD C
  have hsq := pow_le_pow_left₀ (posDef_minEigenvalue_pos hA).le
    (le_add_of_nonneg_right (posSemidef_minEigenvalue_nonneg hCtDC)) 2
  exact bptPrecondMatrix_spectrum_pos_and_mem_Ioc_of_maxEigenvalue C hA hD hB hα hβ
    (hparam.trans (mul_le_mul_of_nonneg_left hsq (by positivity))) hμ

/-- **Normalized liquid-crystal spectral reality, positivity, and enclosure** (`B * Bᵀ = 1`). -/
theorem bptPrecondMatrix_spectrum_of_mul_transpose_eq_one [Nonempty n] (C : Matrix p n ℝ)
    (hA : A.PosDef) (hD : D.PosDef) (hBBt : B * Bᵀ = 1) (hα : 0 < α) (hβ : 0 < β)
    (hparam : α / β ≤ (1 / 4) * (hA.isHermitian.isSymm.minEigenvalue) ^ 2)
    {μ : ℂ} (hμ : μ ∈ spectrum ℂ ((bptPrecondMatrix A B C D α β).map Complex.ofReal)) :
    μ.im = 0 ∧ μ.re ∈ Set.Ioc 0
      (1 + (posSemidef_transpose_mul_inv_mul hD C).isHermitian.isSymm.maxEigenvalue /
        hA.isHermitian.isSymm.minEigenvalue) := by
  set hBtB := posSemidef_transpose_mul_self B
  have hmax_nn := (posSemidef_minEigenvalue_nonneg hBtB).trans
    hBtB.isHermitian.isSymm.minEigenvalue_le_maxEigenvalue
  have hmax_sq_le : (hBtB.isHermitian.isSymm.maxEigenvalue) ^ 2 ≤ 1 := by
    simpa only [one_pow] using pow_le_pow_left₀ hmax_nn
      (maxEigenvalue_transpose_mul_self_le_one_of_mul_transpose_eq_one hBBt) 2
  exact bptPrecondMatrix_spectrum_pos_and_mem_Ioc_of_maxEigenvalue_le_minEigenvalue_sq
    C hA hD (hasFullRowRank_of_mul_transpose_eq_one hBBt) hα hβ
    ((mul_le_of_le_one_right (by positivity) hmax_sq_le).trans hparam) hμ

/-! ### 3. Real Eigenvector Characterizations and Counterexamples -/
/-- Exact block-system equivalence for real eigenpairs of `bptPrecondMatrix A B C D α β`. -/
theorem bptPrecondMatrix_mulVec_vec3_eq_smul_iff_system (hA : A.PosDef) (hD : D.PosDef)
    (B : Matrix m n ℝ) (C : Matrix p n ℝ) (hα : 0 < α) (hβ : 0 < β)
    (μ : ℝ) (x : n → ℝ) (y : m → ℝ) (z : p → ℝ) :
    bptPrecondMatrix A B C D α β *ᵥ vec3 x y z = μ • vec3 x y z ↔
      A *ᵥ x + Bᵀ *ᵥ y + Cᵀ *ᵥ z = μ • (A *ᵥ x + α • (Bᵀ *ᵥ (B *ᵥ x)) + Bᵀ *ᵥ y) ∧
      B *ᵥ x = μ • (B *ᵥ x - β • y) ∧ (1 - μ) • (C *ᵥ x - D *ᵥ z) = 0 := by
  rw [bptPrecondMatrix_def]
  exact inv_bptQ_mul_dspMatrix_mulVec_vec3_iff (isUnit_bptQ hA hD B C hα hβ) μ x y z

/-- **Exact characterization of `μ = 1` fixed vectors for general `B`**. -/
theorem bptPrecondMatrix_mulVec_vec3_eq_self_iff (hA : A.PosDef) (hD : D.PosDef)
    (B : Matrix m n ℝ) (C : Matrix p n ℝ) (hα : 0 < α) (hβ : 0 < β)
    (x : n → ℝ) (y : m → ℝ) (z : p → ℝ) :
    bptPrecondMatrix A B C D α β *ᵥ vec3 x y z = vec3 x y z ↔
      y = 0 ∧ Cᵀ *ᵥ z = α • (Bᵀ *ᵥ (B *ᵥ x)) := by
  have hsys := bptPrecondMatrix_mulVec_vec3_eq_smul_iff_system hA hD B C hα hβ 1 x y z
  simp only [one_smul, sub_self, zero_smul, and_true] at hsys; rw [hsys]
  refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun ⟨hy, hCz⟩ ↦ by subst hy; simp [hCz]⟩
  have hy : y = 0 := (smul_eq_zero.mp (sub_eq_self.mp h2.symm)).resolve_left hβ.ne'
  rw [hy, mulVec_zero, add_zero, add_zero] at h1; exact ⟨hy, add_left_cancel h1⟩

/-- **Forward implication under `B * Bᵀ = 1` at `μ = 1`**: `y = 0` and
`B *ᵥ (x - (1 / α) • (Cᵀ *ᵥ z)) = 0`. -/
theorem bptPrecondMatrix_mulVec_vec3_eq_self_imp_ker (C : Matrix p n ℝ)
    (hA : A.PosDef) (hD : D.PosDef) (hBBt : B * Bᵀ = 1) (hα : 0 < α) (hβ : 0 < β)
    {x : n → ℝ} {y : m → ℝ} {z : p → ℝ}
    (heig : bptPrecondMatrix A B C D α β *ᵥ vec3 x y z = vec3 x y z) :
    y = 0 ∧ B *ᵥ (x - (1 / α) • (Cᵀ *ᵥ z)) = 0 := by
  obtain ⟨hy, hCz⟩ := (bptPrecondMatrix_mulVec_vec3_eq_self_iff hA hD B C hα hβ x y z).mp heig
  exact ⟨hy, by rw [mulVec_sub, mulVec_smul, hCz, mulVec_smul, smul_smul,
    one_div_mul_cancel hα.ne', one_smul, mulVec_mulVec, hBBt, one_mulVec, sub_self]⟩

/-- **Exact `μ = 1` fixed-vector characterization under `B * Bᵀ = 1`** via `range Bᵀ`. -/
theorem bptPrecondMatrix_mulVec_vec3_eq_self_iff_of_mul_transpose_eq_one (C : Matrix p n ℝ)
    (hA : A.PosDef) (hD : D.PosDef) (hBBt : B * Bᵀ = 1) (hα : 0 < α) (hβ : 0 < β)
    (x : n → ℝ) (y : m → ℝ) (z : p → ℝ) :
    bptPrecondMatrix A B C D α β *ᵥ vec3 x y z = vec3 x y z ↔
      y = 0 ∧ B *ᵥ (x - (1 / α) • (Cᵀ *ᵥ z)) = 0 ∧ Cᵀ *ᵥ z ∈ LinearMap.range Bᵀ.mulVecLin := by
  refine ⟨fun heig ↦ ?_, fun ⟨hy, hker, ⟨w, hw⟩⟩ ↦ ?_⟩
  · obtain ⟨hy, hker⟩ := bptPrecondMatrix_mulVec_vec3_eq_self_imp_ker C hA hD hBBt hα hβ heig
    obtain ⟨_, hCz⟩ := (bptPrecondMatrix_mulVec_vec3_eq_self_iff hA hD B C hα hβ x y z).mp heig
    exact ⟨hy, hker, ⟨α • (B *ᵥ x), by rw [mulVecLin_apply, mulVec_smul, hCz]⟩⟩
  · rw [bptPrecondMatrix_mulVec_vec3_eq_self_iff hA hD B C hα hβ]; rw [mulVecLin_apply] at hw
    have hsub : B *ᵥ x = (1 / α) • (B *ᵥ (Cᵀ *ᵥ z)) :=
      sub_eq_zero.mp (by rwa [mulVec_sub, mulVec_smul] at hker)
    have hBx : B *ᵥ x = (1 / α) • w := by rw [hsub, ← hw, mulVec_mulVec, hBBt, one_mulVec]
    exact ⟨hy, by rw [hBx, mulVec_smul, smul_smul, mul_one_div_cancel hα.ne', one_smul, hw]⟩

/-- **Exact `μ ≠ 1` eigenvector characterization** for `μ ≠ 0` and `μ ≠ 1`. -/
theorem bptPrecondMatrix_mulVec_vec3_eq_smul_iff_of_ne_one (hA : A.PosDef) (hD : D.PosDef)
    (B : Matrix m n ℝ) (C : Matrix p n ℝ) (hα : 0 < α) (hβ : 0 < β)
    {μ : ℝ} (hμ0 : μ ≠ 0) (hμ1 : μ ≠ 1) (x : n → ℝ) (y : m → ℝ) (z : p → ℝ) :
    bptPrecondMatrix A B C D α β *ᵥ vec3 x y z = μ • vec3 x y z ↔
      y = ((μ - 1) / (β * μ)) • (B *ᵥ x) ∧ z = D⁻¹ *ᵥ (C *ᵥ x) ∧
      ((1 - μ) • A - (((1 + α * β) * μ ^ 2 - 2 * μ + 1) / (β * μ)) • (Bᵀ * B) +
        Cᵀ * D⁻¹ * C) *ᵥ x = 0 :=
  (bptPrecondMatrix_mulVec_vec3_eq_smul_iff_system hA hD B C hα hβ μ x y z).trans
    (bpt_system_iff_of_ne_one hD.isUnit hβ.ne' hμ0 hμ1 x y z)

/-- **Real non-unit eigenpair structure and normalized quadratic equation**. -/
theorem bptPrecondMatrix_eigenpair_ne_one (C : Matrix p n ℝ)
    (hA : A.PosDef) (hD : D.PosDef) (hB : B.HasFullRowRank) (hα : 0 < α) (hβ : 0 < β)
    {μ : ℝ} {x : n → ℝ} {y : m → ℝ} {z : p → ℝ} (hu : vec3 x y z ≠ 0)
    (heig : bptPrecondMatrix A B C D α β *ᵥ vec3 x y z = μ • vec3 x y z) (hμ1 : μ ≠ 1) :
    let a := x ⬝ᵥ (A *ᵥ x); let b := x ⬝ᵥ ((Bᵀ * B) *ᵥ x); let c := x ⬝ᵥ ((Cᵀ * D⁻¹ * C) *ᵥ x)
    μ ≠ 0 ∧ x ≠ 0 ∧ y = ((μ - 1) / (β * μ)) • (B *ᵥ x) ∧ z = D⁻¹ *ᵥ (C *ᵥ x) ∧
      vec3 x y z = vec3 x (((μ - 1) / (β * μ)) • (B *ᵥ x)) (D⁻¹ *ᵥ (C *ᵥ x)) ∧
      ((1 - μ) • A - (((1 + α * β) * μ ^ 2 - 2 * μ + 1) / (β * μ)) • (Bᵀ * B) +
        Cᵀ * D⁻¹ * C) *ᵥ x = 0 ∧
      μ ^ 2 - ((β * a + 2 * b + β * c) / (β * a + α * β * b + b)) * μ +
        b / (β * a + α * β * b + b) = 0 := by
  have hP_unit := (isUnit_bptPrecondMatrix_iff_hasFullRowRank hA hD B C hα hβ).mpr hB
  have hμ0 : μ ≠ 0 := ne_zero_of_isUnit_mulVec_eq_smul hP_unit hu heig
  obtain ⟨hy, hz, hprimal⟩ :=
    (bptPrecondMatrix_mulVec_vec3_eq_smul_iff_of_ne_one hA hD B C hα hβ hμ0 hμ1 x y z).mp heig
  have hx_ne : x ≠ 0 := fun hx0 ↦ hu (vec3_eq_zero_iff.mpr
    ⟨hx0, by simp [hy, hx0], by simp [hz, hx0]⟩)
  set a := x ⬝ᵥ (A *ᵥ x); set b := x ⬝ᵥ ((Bᵀ * B) *ᵥ x); set c := x ⬝ᵥ ((Cᵀ * D⁻¹ * C) *ᵥ x)
  have ha_pos : 0 < a := by simpa [a, star_trivial] using hA.dotProduct_mulVec_pos hx_ne
  have hb_nn : 0 ≤ b := by
    simpa [b, star_trivial] using (posSemidef_transpose_mul_self B).dotProduct_mulVec_nonneg x
  have hdenom_pos : 0 < β * a + α * β * b + b := by positivity
  have hquad : μ ^ 2 - ((β * a + 2 * b + β * c) / (β * a + α * β * b + b)) * μ +
      b / (β * a + α * β * b + b) = 0 := by
    have hdot := congr_arg (x ⬝ᵥ ·) hprimal
    rw [dotProduct_zero, add_mulVec, sub_mulVec, smul_mulVec, smul_mulVec, dotProduct_add,
      dotProduct_sub, dotProduct_smul, dotProduct_smul] at hdot
    simp only [smul_eq_mul] at hdot
    change (1 - μ) * a - (((1 + α * β) * μ ^ 2 - 2 * μ + 1) / (β * μ)) * b + c = 0 at hdot
    field_simp [hβ.ne', hμ0, hdenom_pos.ne'] at hdot ⊢; linear_combination -hdot
  exact ⟨hμ0, hx_ne, hy, hz, by rw [hy, hz], hprimal, hquad⟩
end DecidableBlocks
end SpectralAndEigenstructure

section Counterexamples
private lemma isRankDeficient_fin2_fin4_of_row1_zero (C : Matrix (Fin 2) (Fin 4) ℝ)
    (h1 : ∀ j, C 1 j = 0) : IsRankDeficient C := by
  rw [isRankDeficient_iff]
  have hfac : C = Matrix.of ![![(1 : ℝ)], ![0]] * Matrix.of ![C 0] := by
    ext i j; fin_cases i <;> simp [Matrix.mul_apply, h1 j]
  have hle : C.rank ≤ 1 := hfac ▸ (Matrix.rank_mul_le_left _ _).trans
    (by simpa using (Matrix.of ![![(1 : ℝ)], ![0]]).rank_le_width)
  simp only [Fintype.card_fin]; omega
private lemma hasFullRowRank_two_e0 : (Matrix.of ![![(2 : ℝ), 0, 0, 0]]).HasFullRowRank :=
  hasFullRowRank_iff_surjective_mulVec.mpr fun y ↦ ⟨![y 0 / 2, 0, 0, 0], by
    ext i; fin_cases i; simp [mulVec, dotProduct, Fin.sum_univ_four]; ring⟩
private lemma mul_transpose_eq_one_e0 :
    (Matrix.of ![![(1 : ℝ), 0, 0, 0]]) * (Matrix.of ![![(1 : ℝ), 0, 0, 0]])ᵀ = 1 := by
  ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply, Fin.sum_univ_four]

/-- **Counterexample without `B * Bᵀ = 1`**: on `Fin 4`, `Fin 1`, `Fin 2`, `bptPrecondMatrix`
satisfies `B * Bᵀ = diagonal ![4]`, `B.HasFullRowRank`, `IsRankDeficient C`, and
`α / β ≤ (1 / 4) * λ_min(A) ^ 2`, yet has non-real eigenvalue `(9 + i √15) / 12`. -/
theorem exists_bptPrecondMatrix_nonreal_eigenvalue_counterexample :
    let A : Matrix (Fin 4) (Fin 4) ℝ := 1; let D : Matrix (Fin 2) (Fin 2) ℝ := 1
    let B : Matrix (Fin 1) (Fin 4) ℝ := Matrix.of ![![2, 0, 0, 0]]
    let C : Matrix (Fin 2) (Fin 4) ℝ := 0; let α : ℝ := 1 / 4; let β : ℝ := 1
    ∃ (hA : A.PosDef) (μ : ℂ),
      D.PosDef ∧ Fintype.card (Fin 1) + Fintype.card (Fin 2) < Fintype.card (Fin 4) ∧
      B.HasFullRowRank ∧ B * Bᵀ = diagonal ![4] ∧ B * Bᵀ ≠ 1 ∧ IsRankDeficient C ∧
      0 < α ∧ 0 < β ∧ α / β ≤ (1 / 4) * (hA.isHermitian.isSymm.minEigenvalue) ^ 2 ∧
      μ ∈ spectrum ℂ ((bptPrecondMatrix A B C D α β).map Complex.ofReal) ∧ μ.im ≠ 0 := by
  intro A D B C α β; have hA : A.PosDef := PosDef.one; have hD : D.PosDef := PosDef.one
  have hBBt : B * Bᵀ = diagonal ![4] := by
    ext i j; fin_cases i; fin_cases j; simp [B, Matrix.mul_apply, Fin.sum_univ_four]; norm_num
  have hBBt_ne : B * Bᵀ ≠ 1 := fun h1 ↦ by
    have h00 := congr_fun (congr_fun (hBBt.symm.trans h1) 0) 0; norm_num at h00
  have hminA : hA.isHermitian.isSymm.minEigenvalue = 1 := le_antisymm
    ((hA.isHermitian.isSymm.eigenvalue_mem_Icc_of_mulVec_eq_smul
      (v := (![1, 0, 0, 0] : Fin 4 → ℝ)) (fun h0 ↦ by simpa using congr_fun h0 0) (by simp [A])).1)
    (hA.isHermitian.isSymm.le_minEigenvalue_of_forall_dotProduct_le fun v ↦ by simp [A])
  set μ : ℂ := ((9 / 12 : ℝ) : ℂ) + ((Real.sqrt 15 / 12 : ℝ) : ℂ) * Complex.I
  have hμ_im_pos : 0 < μ.im := by
    rw [show μ.im = Real.sqrt 15 / 12 by simp [μ]]
    exact div_pos (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)
  have hμ_ne : μ ≠ 0 := fun h0 ↦ hμ_im_pos.ne' (by rw [h0, Complex.zero_im])
  have hμ_quad : 6 * μ ^ 2 - 9 * μ + 4 = 0 := by
    have h15 : (((Real.sqrt 15 : ℝ) : ℂ) ^ 2) = 15 := by
      exact_mod_cast Real.sq_sqrt (show (0 : ℝ) ≤ 15 by norm_num)
    have hstep : (12 * μ - 9) ^ 2 = -15 := by
      rw [show 12 * μ - 9 = ((Real.sqrt 15 : ℝ) : ℂ) * Complex.I by simp [μ]; ring,
        mul_pow, h15, Complex.I_sq]; norm_num
    linear_combination (1 / 24 : ℂ) * hstep
  clear_value μ; set x : Fin 4 → ℂ := ![1, 0, 0, 0]; set y : Fin 1 → ℂ := ![2 * (μ - 1) / μ]
  have hBx : (B.map Complex.ofReal) *ᵥ x = ![2] := by
    ext j; fin_cases j; simp [B, x, mulVec, dotProduct, Fin.sum_univ_four]
  have hBty : ∀ w : Fin 1 → ℂ, (B.map Complex.ofReal)ᵀ *ᵥ w = ![2 * w 0, 0, 0, 0] := by
    intro w; ext i; fin_cases i <;> simp [B, mulVec, dotProduct]
  have hu_ne : vec3 x y (0 : Fin 2 → ℂ) ≠ 0 := fun h0 ↦ by
    simpa [x] using congr_fun (vec3_eq_zero_iff.mp h0).1 0
  have heig : ((bptPrecondMatrix A B C D α β).map Complex.ofReal) *ᵥ vec3 x y 0 =
      μ • vec3 x y 0 := by
    rw [bptPrecondMatrix_map_ofReal_mulVec_vec3_iff hA hD B C (by norm_num) (by norm_num)]
    have hAx : (A.map Complex.ofReal) *ᵥ x = x := by
      ext i; fin_cases i <;> simp [A, x, mulVec, dotProduct, Fin.sum_univ_four]
    refine ⟨?_, ?_, by simp [C, D, x]⟩
    · rw [hAx, hBx, hBty y, hBty ![2]]; ext i; fin_cases i <;> simp [C, α, x, y]
      field_simp [hμ_ne]; linear_combination -4 * hμ_quad
    · rw [hBx]; ext j; fin_cases j; simp [β, y]; field_simp [hμ_ne]; ring
  exact ⟨hA, μ, hD, by decide, hasFullRowRank_two_e0, hBBt, hBBt_ne,
    isRankDeficient_fin2_fin4_of_row1_zero C (fun _ ↦ rfl), by norm_num, by norm_num,
    by rw [hminA]; norm_num,
    Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨vec3 x y 0, hu_ne, heig⟩, hμ_im_pos.ne'⟩

/-- **Counterexample to sufficiency of `B *ᵥ (x - (1 / α) • (Cᵀ *ᵥ z)) = 0` at `μ = 1`**. -/
theorem exists_th4_case1_not_eigenvector_counterexample :
    let A : Matrix (Fin 4) (Fin 4) ℝ := 1; let D : Matrix (Fin 2) (Fin 2) ℝ := 1
    let B : Matrix (Fin 1) (Fin 4) ℝ := Matrix.of ![![1, 0, 0, 0]]
    let C : Matrix (Fin 2) (Fin 4) ℝ := Matrix.of ![![0, 1, 0, 0], ![0, 0, 0, 0]]
    let x : Fin 4 → ℝ := 0; let z : Fin 2 → ℝ := ![1, 0]
    A.PosDef ∧ D.PosDef ∧ B * Bᵀ = 1 ∧ B.HasFullRowRank ∧ IsRankDeficient C ∧
      Fintype.card (Fin 1) + Fintype.card (Fin 2) < Fintype.card (Fin 4) ∧
      vec3 x (0 : Fin 1 → ℝ) z ≠ 0 ∧ B *ᵥ (x - (1 / (1 : ℝ)) • (Cᵀ *ᵥ z)) = 0 ∧
      Cᵀ *ᵥ z ∉ LinearMap.range Bᵀ.mulVecLin ∧
      bptPrecondMatrix A B C D 1 1 *ᵥ vec3 x 0 z ≠ vec3 x 0 z := by
  intro A D B C x z; have hBBt : B * Bᵀ = 1 := mul_transpose_eq_one_e0
  have hu_ne : vec3 x (0 : Fin 1 → ℝ) z ≠ 0 := fun h0 ↦ by
    simpa [z] using congr_fun (vec3_eq_zero_iff.mp h0).2.2 0
  have hker : B *ᵥ (x - (1 / (1 : ℝ)) • (Cᵀ *ᵥ z)) = 0 := by
    ext i; fin_cases i; simp [B, C, x, z, mulVec, dotProduct, Fin.sum_univ_four]
  have hnot_range : Cᵀ *ᵥ z ∉ LinearMap.range Bᵀ.mulVecLin := by
    rintro ⟨w, hw⟩; have h1 := congr_fun hw 1
    simp [B, C, z, mulVec, dotProduct, Fin.sum_univ_two] at h1
  have hnot_eig : bptPrecondMatrix A B C D 1 1 *ᵥ vec3 x 0 z ≠ vec3 x 0 z :=
    fun heig ↦ hnot_range ((bptPrecondMatrix_mulVec_vec3_eq_self_iff_of_mul_transpose_eq_one
      C PosDef.one PosDef.one hBBt zero_lt_one zero_lt_one x 0 z).mp heig).2.2
  exact ⟨PosDef.one, PosDef.one, hBBt, hasFullRowRank_of_mul_transpose_eq_one hBBt,
    isRankDeficient_fin2_fin4_of_row1_zero C (fun j ↦ by fin_cases j <;> rfl),
    by decide, hu_ne, hker, hnot_range, hnot_eig⟩

/-- **Counterexample to necessity of `B *ᵥ (x - (1 / α) • (Cᵀ *ᵥ z)) = 0` when `B * Bᵀ ≠ 1`**. -/
theorem exists_th4_case1_unnormalized_counterexample :
    let A : Matrix (Fin 4) (Fin 4) ℝ := 1; let D : Matrix (Fin 2) (Fin 2) ℝ := 1
    let B : Matrix (Fin 1) (Fin 4) ℝ := Matrix.of ![![2, 0, 0, 0]]
    let C : Matrix (Fin 2) (Fin 4) ℝ := Matrix.of ![![4, 0, 0, 0], ![0, 0, 0, 0]]
    let x : Fin 4 → ℝ := ![1, 0, 0, 0]; let z : Fin 2 → ℝ := ![1, 0]
    A.PosDef ∧ D.PosDef ∧ B.HasFullRowRank ∧ IsRankDeficient C ∧
      vec3 x (0 : Fin 1 → ℝ) z ≠ 0 ∧ bptPrecondMatrix A B C D 1 1 *ᵥ vec3 x 0 z = vec3 x 0 z ∧
      B *ᵥ (x - (1 / (1 : ℝ)) • (Cᵀ *ᵥ z)) ≠ 0 := by
  intro A D B C x z
  have hu_ne : vec3 x (0 : Fin 1 → ℝ) z ≠ 0 := fun h0 ↦ by
    simpa [x] using congr_fun (vec3_eq_zero_iff.mp h0).1 0
  have hCtz : Cᵀ *ᵥ z = ![4, 0, 0, 0] := by
    ext i; fin_cases i <;> simp [C, z, mulVec, dotProduct, Fin.sum_univ_two]
  have heig : bptPrecondMatrix A B C D 1 1 *ᵥ vec3 x 0 z = vec3 x 0 z := by
    rw [bptPrecondMatrix_mulVec_vec3_eq_self_iff PosDef.one PosDef.one B C zero_lt_one zero_lt_one,
      hCtz]
    refine ⟨rfl, ?_⟩; ext i; fin_cases i <;> simp [B, x, mulVec, dotProduct]; norm_num
  have hnot_ker : B *ᵥ (x - (1 / (1 : ℝ)) • (Cᵀ *ᵥ z)) ≠ 0 := fun h0 ↦ by
    rw [hCtz] at h0; have h := congr_fun h0 0
    norm_num [B, x, mulVec, dotProduct, Fin.sum_univ_four] at h
  exact ⟨PosDef.one, PosDef.one, hasFullRowRank_two_e0,
    isRankDeficient_fin2_fin4_of_row1_zero C (fun j ↦ by fin_cases j <;> rfl),
    hu_ne, heig, hnot_ker⟩

/-- **Counterexample to `- Cᵀ * D⁻¹ * C` in the printed primal display**: exhibits an explicit
`μ = 2` eigenvector `(x; 0; z)` on `Fin 4`, `Fin 1`, `Fin 2` (`A = 1`, `D = 1`, `B * Bᵀ = 1`,
`IsRankDeficient C`, `α = β = 1`) for which `((1 - μ) • A - (((1 + α * β) * μ ^ 2 - 2 * μ + 1) /
(β * μ)) • (Bᵀ * B) - Cᵀ * D⁻¹ * C) *ᵥ x ≠ 0`. -/
theorem exists_th4_eq49_sign_counterexample :
    let A : Matrix (Fin 4) (Fin 4) ℝ := 1; let D : Matrix (Fin 2) (Fin 2) ℝ := 1
    let B : Matrix (Fin 1) (Fin 4) ℝ := Matrix.of ![![1, 0, 0, 0]]
    let C : Matrix (Fin 2) (Fin 4) ℝ := Matrix.of ![![0, 1, 0, 0], ![0, 0, 0, 0]]
    let x : Fin 4 → ℝ := ![0, 1, 0, 0]; let z : Fin 2 → ℝ := ![1, 0]; let μ : ℝ := 2
    A.PosDef ∧ D.PosDef ∧ B * Bᵀ = 1 ∧ B.HasFullRowRank ∧ IsRankDeficient C ∧
      vec3 x (0 : Fin 1 → ℝ) z ≠ 0 ∧ μ ≠ 1 ∧
      bptPrecondMatrix A B C D 1 1 *ᵥ vec3 x 0 z = μ • vec3 x 0 z ∧
      ((1 - μ) • A - (((1 + 1 * 1) * μ ^ 2 - 2 * μ + 1) / (1 * μ)) • (Bᵀ * B) -
        Cᵀ * D⁻¹ * C) *ᵥ x ≠ 0 := by
  intro A D B C x z μ; have hBBt : B * Bᵀ = 1 := mul_transpose_eq_one_e0
  have hu_ne : vec3 x (0 : Fin 1 → ℝ) z ≠ 0 := fun h0 ↦ by
    simpa [x] using congr_fun (vec3_eq_zero_iff.mp h0).1 1
  have hBx : B *ᵥ x = 0 := by ext j; fin_cases j; simp [B, x, mulVec, dotProduct, Fin.sum_univ_four]
  have hCx : C *ᵥ x = z := by
    ext k; fin_cases k <;> simp [C, x, z, mulVec, dotProduct, Fin.sum_univ_four]
  have hCtz : Cᵀ *ᵥ z = x := by
    ext i; fin_cases i <;> simp [C, x, z, mulVec, dotProduct, Fin.sum_univ_two]
  have heig : bptPrecondMatrix A B C D 1 1 *ᵥ vec3 x 0 z = μ • vec3 x 0 z := by
    rw [bptPrecondMatrix_mulVec_vec3_eq_smul_iff_system PosDef.one PosDef.one B C
      zero_lt_one zero_lt_one]
    refine ⟨?_, by simp [hBx], by simp [hCx]⟩
    rw [show A *ᵥ x = x from one_mulVec x, hBx, mulVec_zero, smul_zero, add_zero, add_zero, hCtz,
      ← two_smul ℝ x]
  have hminus_ne :
      ((1 - μ) • A - (((1 + 1 * 1) * μ ^ 2 - 2 * μ + 1) / (1 * μ)) • (Bᵀ * B) -
        Cᵀ * D⁻¹ * C) *ᵥ x ≠ 0 := fun h0 ↦ by
    rw [show D⁻¹ = 1 from inv_one, Matrix.mul_one, sub_mulVec, sub_mulVec, smul_mulVec,
      show A *ᵥ x = x from one_mulVec x, smul_mulVec, ← mulVec_mulVec, hBx, mulVec_zero,
      smul_zero, sub_zero, ← mulVec_mulVec, hCx, hCtz] at h0
    have h1 := congr_fun h0 1; simp [x, μ] at h1
  exact ⟨PosDef.one, PosDef.one, hBBt, hasFullRowRank_of_mul_transpose_eq_one hBBt,
    isRankDeficient_fin2_fin4_of_row1_zero C (fun j ↦ by fin_cases j <;> rfl),
    hu_ne, by norm_num, heig, hminus_ne⟩
end Counterexamples
end Papers.arxiv_2608_09603
