module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zilin Jiang, Jeck Lim, Skand Parvatikar,
   "Unbalancing unit vectors", arXiv:2609.31389, https://arxiv.org/abs/2609.31389. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible

import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Spectral Decomposition, Support Components, and Sign Switching

This file develops the spectral decomposition, support-graph block structure, symmetric
Perron--Frobenius properties, and diagonal sign-switching infrastructure for symmetric hollow
matrices under standard Lean axioms, formalizing the matrix-theoretic ingredients of
"Unbalancing unit vectors" (`arXiv:2609.31389`).

## Main declarations

* `Papers.arxiv_2609_31389.absMatrix`: entrywise absolute value `|M|` of a real square matrix.
* `Papers.arxiv_2609_31389.posEigenvalueSum`: basis-independent sum of strictly positive roots of
  the characteristic polynomial of `M`, coinciding for symmetric `M` with the sum of positive
  spectral eigenvalues and bounding the multiplicity of `-1` when `M` is hollow.
* `Papers.arxiv_2609_31389.posPart`, `Papers.arxiv_2609_31389.negPart`: positive and negative
  spectral parts `Q` and `R` of a symmetric matrix `M = Q + R`, together with positive
  semidefiniteness, trace, kernel/range orthogonality, orthogonal projection composition
  `M ∘ \mathrm{Proj}_{\mathrm{im}\, Q} = Q`, and `-R = \mathrm{Proj}_{\mathrm{im}\, R}` when every
  negative eigenvalue equals `-1`.
* `Papers.arxiv_2609_31389.supportRel`, `Papers.arxiv_2609_31389.supportSetoid`: reflexive
  transitive closure of nonzero matrix entries, partitioning a symmetric matrix into isolated zero
  blocks and nontrivial irreducible blocks with additive characteristic-polynomial multiplicities.
* `Papers.arxiv_2609_31389.exists_unique_pos_unit_eigenvector_of_isIrreducible`: existence,
  uniqueness, simplicity, and spectral-radius dominance of the positive unit Perron eigenvector of
  an irreducible real matrix.
* `Papers.arxiv_2609_31389.exists_sign_diagonal_conj_eq_neg_absMatrix`: diagonal `±1` switching
  conjugation `D M D = -|M|` for symmetric hollow matrices whose negative eigenvalues are all `-1`
  and admit a subinvariant nonnegative vector `|M| q ≤ q` positive on nonzero rows.

## Source correspondence

* Lines 168--183 (`\label{lem:main}` proof setup): `posEigenvalueSum`, `posPart`, `negPart`,
  `posPart_add_negPart`, `trace_posPart`, `range_posPart_le_ker_negPart`,
  `finrank_eigenspace_neg_one_le_posEigenvalueSum`.
* Lines 270--290: `absMatrix`, `supportRel`, `supportSetoid`,
  `exists_sign_diagonal_conj_eq_neg_absMatrix_of_isIrreducible`,
  `exists_sign_diagonal_conj_eq_neg_absMatrix`.
* Lines 305--307 (`\label{lem:rigidity}` Perron setup) and lines 366--399 (`\label{thm:equalities}`
  spectral projection, PSD zero-diagonal, and support-component decomposition):
  `toEuclideanLin_comp_starProjection_range_posPart`,
  `toEuclideanLin_neg_negPart_eq_starProjection`, `posSemidef_apply_eq_zero_of_diag_eq_zero`,
  `eq_zero_of_neg_posSemidef_of_diag_eq_zero`, `charpoly_eq_prod_supportQuotient`,
  `rootMultiplicity_neg_one_eq_sum_isNonIsolatedSupportClass`.

## Formalization Notes

None.
-/

public section

open scoped Matrix InnerProductSpace

namespace Papers.arxiv_2609_31389

/-! ### Entrywise absolute value of a real matrix -/

/-- Entrywise absolute value `|M|` of a square real matrix `M`. -/
def absMatrix {ι : Type*} (M : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  M.map abs

theorem absMatrix_def {ι : Type*} (M : Matrix ι ι ℝ) : absMatrix M = M.map abs := by
  rfl

@[simp, grind =]
theorem absMatrix_apply {ι : Type*} (M : Matrix ι ι ℝ) (i j : ι) :
    absMatrix M i j = |M i j| := by
  rfl

@[simp]
theorem absMatrix_zero {ι : Type*} : absMatrix (0 : Matrix ι ι ℝ) = 0 := by
  ext i j
  simp

@[simp]
theorem absMatrix_neg {ι : Type*} (M : Matrix ι ι ℝ) : absMatrix (-M) = absMatrix M := by
  ext i j
  simp

@[simp]
theorem absMatrix_transpose {ι : Type*} (M : Matrix ι ι ℝ) :
    (absMatrix M)ᵀ = absMatrix Mᵀ := by
  ext i j
  simp

theorem isSymm_absMatrix {ι : Type*} {M : Matrix ι ι ℝ} (hM : M.IsSymm) :
    (absMatrix M).IsSymm := by
  ext i j
  simp [hM.apply i j]

theorem nonneg_absMatrix {ι : Type*} (M : Matrix ι ι ℝ) (i j : ι) :
    0 ≤ absMatrix M i j :=
  abs_nonneg (M i j)

theorem absMatrix_submatrix {ι κ : Type*} (M : Matrix ι ι ℝ) (f : κ → ι) :
    absMatrix (M.submatrix f f) = (absMatrix M).submatrix f f := by
  ext i j
  simp

theorem abs_mulVec_apply_le_absMatrix_mulVec {ι : Type*} [Fintype ι]
    (M : Matrix ι ι ℝ) (v : ι → ℝ) (i : ι) :
    |(M *ᵥ v) i| ≤ (absMatrix M *ᵥ fun j ↦ |v j|) i := by
  simp only [Matrix.mulVec, dotProduct, absMatrix_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [abs_mul]

theorem abs_mulVec_le_absMatrix_mulVec {ι : Type*} [Fintype ι]
    (M : Matrix ι ι ℝ) (v : ι → ℝ) :
    (fun i ↦ |(M *ᵥ v) i|) ≤ absMatrix M *ᵥ fun j ↦ |v j| :=
  abs_mulVec_apply_le_absMatrix_mulVec M v

theorem absMatrix_eq_self_of_nonneg {ι : Type*} {M : Matrix ι ι ℝ}
    (hM : ∀ i j, 0 ≤ M i j) : absMatrix M = M := by
  ext i j
  exact abs_of_nonneg (hM i j)

theorem absMatrix_eq_neg_of_nonpos {ι : Type*} {M : Matrix ι ι ℝ}
    (hM : ∀ i j, M i j ≤ 0) : absMatrix M = -M := by
  ext i j
  exact abs_of_nonpos (hM i j)

/-! ### Eigenvalue characterizations and positive eigenvalue sum -/

/-- `μ` is an eigenvalue of `Matrix.toEuclideanLin M` if and only if `M *ᵥ v = μ • v` for some
nonzero vector `v : ι → ℝ`. -/
theorem hasEigenvalue_toEuclideanLin_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} {μ : ℝ} :
    Module.End.HasEigenvalue (Matrix.toEuclideanLin M) μ ↔
      ∃ v : ι → ℝ, v ≠ 0 ∧ M *ᵥ v = μ • v := by
  constructor
  · intro h
    obtain ⟨x, hx_mem, hx_ne⟩ := h.exists_hasEigenvector
    rw [Module.End.mem_eigenspace_iff] at hx_mem
    refine ⟨WithLp.ofLp x, fun h0 ↦ hx_ne (WithLp.ofLp_injective 2 h0), ?_⟩
    simpa [Matrix.toLpLin_apply] using congrArg WithLp.ofLp hx_mem
  · rintro ⟨v, hv_ne, hMv⟩
    refine Module.End.hasEigenvalue_of_hasEigenvector
      (x := WithLp.toLp 2 v) ⟨?_, fun h0 ↦ hv_ne (congrArg WithLp.ofLp h0)⟩
    rw [Module.End.mem_eigenspace_iff]
    ext i
    simpa [Matrix.toLpLin_apply] using congrFun hMv i

section Eigenvalues

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `μ` is an eigenvalue of `Matrix.toEuclideanLin M` if and only if it is an eigenvalue of
`M.toLin'`. -/
theorem hasEigenvalue_toEuclideanLin_iff_toLin' {M : Matrix ι ι ℝ} {μ : ℝ} :
    Module.End.HasEigenvalue (Matrix.toEuclideanLin M) μ ↔
      Module.End.HasEigenvalue M.toLin' μ := by
  rw [hasEigenvalue_toEuclideanLin_iff, ← Matrix.mem_spectrum_iff_exists_mulVec_eq_smul,
    ← Matrix.spectrum_toLin', Module.End.hasEigenvalue_iff_mem_spectrum]

/-- `μ` is an eigenvalue of `Matrix.toEuclideanLin M` if and only if `μ` is a root of
`M.charpoly`. -/
theorem hasEigenvalue_toEuclideanLin_iff_isRoot_charpoly {M : Matrix ι ι ℝ} {μ : ℝ} :
    Module.End.HasEigenvalue (Matrix.toEuclideanLin M) μ ↔ M.charpoly.IsRoot μ := by
  rw [hasEigenvalue_toEuclideanLin_iff, ← Matrix.mem_spectrum_iff_exists_mulVec_eq_smul,
    Matrix.mem_spectrum_iff_isRoot_charpoly]

/-- For a symmetric real matrix `M`, the dimension of the `μ`-eigenspace of
`Matrix.toEuclideanLin M` equals the number of spectral indices `i : ι` with eigenvalue `μ`. -/
theorem finrank_eigenspace_toEuclideanLin_eq_card_filter {M : Matrix ι ι ℝ}
    (hM : M.IsSymm) (μ : ℝ) :
    Module.finrank ℝ (Module.End.eigenspace (Matrix.toEuclideanLin M) μ) =
      (Finset.univ.filter fun i ↦
        (Matrix.isHermitian_iff_isSymm.mpr hM).eigenvalues i = μ).card := by
  let hMH : M.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hM
  have hsym : (Matrix.toEuclideanLin M).IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr hMH
  rw [← hsym.card_filter_eigenvalues_eq finrank_euclideanSpace μ]
  refine Finset.card_equiv (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))) ?_
  intro k
  rw [Finset.mem_filter, Finset.mem_filter]
  simp [Matrix.IsHermitian.eigenvalues, Matrix.IsHermitian.eigenvalues₀]

/-- For a symmetric real matrix `M`, the number of spectral indices with eigenvalue `μ` equals the
multiplicity of `μ` as a root of `M.charpoly`. -/
theorem card_filter_eigenvalues_eq_rootMultiplicity {M : Matrix ι ι ℝ}
    (hM : M.IsSymm) (μ : ℝ) :
    (Finset.univ.filter fun i ↦
      (Matrix.isHermitian_iff_isSymm.mpr hM).eigenvalues i = μ).card =
      M.charpoly.rootMultiplicity μ := by
  let hMH : M.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hM
  rw [← Polynomial.count_roots, hMH.roots_charpoly_eq_eigenvalues]
  simp only [RCLike.ofReal_real_eq_id, Function.id_comp, Multiset.count_map]
  rw [← Finset.filter_val, ← Finset.card_def]
  congr 1
  ext i
  simp [eq_comm]

/-- For a symmetric real matrix `M`, the dimension of the `μ`-eigenspace of
`Matrix.toEuclideanLin M` equals the multiplicity of `μ` as a root of `M.charpoly`. -/
theorem finrank_eigenspace_toEuclideanLin_eq_rootMultiplicity {M : Matrix ι ι ℝ}
    (hM : M.IsSymm) (μ : ℝ) :
    Module.finrank ℝ (Module.End.eigenspace (Matrix.toEuclideanLin M) μ) =
      M.charpoly.rootMultiplicity μ :=
  (finrank_eigenspace_toEuclideanLin_eq_card_filter hM μ).trans
    (card_filter_eigenvalues_eq_rootMultiplicity hM μ)

/-- For a symmetric real matrix `M`, `μ` is an eigenvalue of `Matrix.toEuclideanLin M` if and only
if `μ` appears among `(Matrix.isHermitian_iff_isSymm.mpr hM).eigenvalues`. -/
theorem hasEigenvalue_toEuclideanLin_iff_exists_eigenvalues {M : Matrix ι ι ℝ}
    (hM : M.IsSymm) {μ : ℝ} :
    Module.End.HasEigenvalue (Matrix.toEuclideanLin M) μ ↔
      ∃ i : ι, (Matrix.isHermitian_iff_isSymm.mpr hM).eigenvalues i = μ := by
  rw [Module.End.hasEigenvalue_iff, ne_eq, ← Submodule.finrank_eq_zero (R := ℝ), ← ne_eq,
    ← Nat.pos_iff_ne_zero, finrank_eigenspace_toEuclideanLin_eq_card_filter hM μ,
    Finset.card_pos, Finset.filter_nonempty_iff]
  simp

/-- Basis-independent sum of strictly positive roots (with multiplicity) of `M.charpoly`. -/
noncomputable def posEigenvalueSum (M : Matrix ι ι ℝ) : ℝ :=
  (M.charpoly.roots.filter (0 < ·)).sum

theorem posEigenvalueSum_def (M : Matrix ι ι ℝ) :
    posEigenvalueSum M = (M.charpoly.roots.filter (0 < ·)).sum := by rfl

theorem posEigenvalueSum_nonneg (M : Matrix ι ι ℝ) : 0 ≤ posEigenvalueSum M := by
  rw [posEigenvalueSum_def]
  exact Multiset.sum_nonneg fun x hx ↦ ((Multiset.mem_filter.mp hx).2).le

/-- For a symmetric matrix `M`, `posEigenvalueSum M` equals the sum of its strictly positive
spectral eigenvalues. -/
theorem posEigenvalueSum_eq_sum_eigenvalues {M : Matrix ι ι ℝ} (hM : M.IsSymm) :
    posEigenvalueSum M =
      ∑ i ∈ Finset.univ.filter
        (fun i ↦ 0 < (Matrix.isHermitian_iff_isSymm.mpr hM).eigenvalues i),
        (Matrix.isHermitian_iff_isSymm.mpr hM).eigenvalues i := by
  let hMH : M.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hM
  rw [posEigenvalueSum_def, hMH.roots_charpoly_eq_eigenvalues]
  simp only [RCLike.ofReal_real_eq_id, Function.id_comp, Multiset.filter_map]
  rfl

/-- For a symmetric hollow matrix `M`, the multiplicity of `-1` as an eigenvalue is at most the sum
of the positive eigenvalues of `M`. -/
theorem finrank_eigenspace_neg_one_le_posEigenvalueSum {M : Matrix ι ι ℝ}
    (hM : M.IsSymm) (hhol : ∀ i, M i i = 0) :
    (Module.finrank ℝ (Module.End.eigenspace (Matrix.toEuclideanLin M) (-1)) : ℝ) ≤
      posEigenvalueSum M := by
  let hMH : M.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hM
  set eig : ι → ℝ := hMH.eigenvalues
  have htr : ∑ i : ι, eig i = 0 := by
    have h1 := hMH.trace_eq_sum_eigenvalues
    simp only [Matrix.trace, Matrix.diag_apply, hhol, Finset.sum_const_zero,
      RCLike.ofReal_real_eq_id] at h1
    exact h1.symm
  have hsplit := Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
    (p := fun i : ι ↦ 0 < eig i) (f := eig)
  rw [htr] at hsplit
  have hpos_eq : posEigenvalueSum M =
      ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ 0 < eig i), (-eig i) := by
    rw [posEigenvalueSum_eq_sum_eigenvalues hM, Finset.sum_neg_distrib]
    change ∑ i ∈ Finset.univ.filter (fun i ↦ 0 < eig i), eig i =
      -∑ i ∈ Finset.univ.filter (fun i ↦ ¬ 0 < eig i), eig i
    linarith
  rw [finrank_eigenspace_toEuclideanLin_eq_card_filter hM (-1), hpos_eq]
  simp only [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
  change (∑ i ∈ Finset.univ.filter (fun i ↦ eig i = -1), (1 : ℝ)) ≤ _
  calc
    ∑ i ∈ Finset.univ.filter (fun i ↦ eig i = -1), (1 : ℝ)
      = ∑ i ∈ Finset.univ.filter (fun i ↦ eig i = -1), (-eig i) :=
          Finset.sum_congr rfl fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
    _ ≤ ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ 0 < eig i), (-eig i) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
          · intro i hi
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
            linarith
          · intro i hi _
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
            linarith

/-- Every nonzero symmetric hollow matrix has at least one strictly negative eigenvalue. -/
theorem exists_neg_eigenvalue_of_ne_zero {M : Matrix ι ι ℝ}
    (hM : M.IsSymm) (hhol : ∀ i, M i i = 0) (hM0 : M ≠ 0) :
    ∃ μ < 0, Module.End.HasEigenvalue (Matrix.toEuclideanLin M) μ := by
  let hMH : M.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hM
  set eig : ι → ℝ := hMH.eigenvalues
  have htr : ∑ i : ι, eig i = 0 := by
    have h1 := hMH.trace_eq_sum_eigenvalues
    simp only [Matrix.trace, Matrix.diag_apply, hhol, Finset.sum_const_zero,
      RCLike.ofReal_real_eq_id] at h1
    exact h1.symm
  by_contra! hnoneg
  have hnn : ∀ i : ι, 0 ≤ eig i := fun i ↦ by
    by_contra! hlt
    exact (hnoneg (eig i) hlt
      ((hasEigenvalue_toEuclideanLin_iff_exists_eigenvalues hM).mpr ⟨i, rfl⟩)).elim
  have hzero : eig = 0 :=
    funext fun i ↦ (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hnn j).mp htr i (Finset.mem_univ i)
  exact hM0 (hMH.eigenvalues_eq_zero_iff.mp hzero)

end Eigenvalues

/-! ### Positive and negative spectral parts of a symmetric matrix -/

section SpectralParts

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Positive spectral part `Q = U \mathrm{diag}(\max(\lambda_i, 0)) U^\top` of a symmetric real
matrix `M`. -/
noncomputable def posPart {M : Matrix ι ι ℝ} (hM : M.IsSymm) : Matrix ι ι ℝ :=
  let hMH : M.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hM
  (hMH.eigenvectorUnitary : Matrix ι ι ℝ) *
    Matrix.diagonal (fun i ↦ max (hMH.eigenvalues i) 0) *
    (hMH.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ

/-- Negative spectral part `R = U \mathrm{diag}(\min(\lambda_i, 0)) U^\top` of a symmetric real
matrix `M`. -/
noncomputable def negPart {M : Matrix ι ι ℝ} (hM : M.IsSymm) : Matrix ι ι ℝ :=
  let hMH : M.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hM
  (hMH.eigenvectorUnitary : Matrix ι ι ℝ) *
    Matrix.diagonal (fun i ↦ min (hMH.eigenvalues i) 0) *
    (hMH.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ

theorem posPart_def {M : Matrix ι ι ℝ} (hM : M.IsSymm) :
    posPart hM =
      ((Matrix.isHermitian_iff_isSymm.mpr hM).eigenvectorUnitary : Matrix ι ι ℝ) *
        Matrix.diagonal (fun i ↦ max ((Matrix.isHermitian_iff_isSymm.mpr hM).eigenvalues i) 0) *
        ((Matrix.isHermitian_iff_isSymm.mpr hM).eigenvectorUnitary : Matrix ι ι ℝ)ᵀ := by
  rfl

theorem negPart_def {M : Matrix ι ι ℝ} (hM : M.IsSymm) :
    negPart hM =
      ((Matrix.isHermitian_iff_isSymm.mpr hM).eigenvectorUnitary : Matrix ι ι ℝ) *
        Matrix.diagonal (fun i ↦ min ((Matrix.isHermitian_iff_isSymm.mpr hM).eigenvalues i) 0) *
        ((Matrix.isHermitian_iff_isSymm.mpr hM).eigenvectorUnitary : Matrix ι ι ℝ)ᵀ := by
  rfl

private theorem eigenvectorUnitary_transpose_mul_self {M : Matrix ι ι ℝ} (hM : M.IsSymm) :
    ((Matrix.isHermitian_iff_isSymm.mpr hM).eigenvectorUnitary : Matrix ι ι ℝ)ᵀ *
      ((Matrix.isHermitian_iff_isSymm.mpr hM).eigenvectorUnitary : Matrix ι ι ℝ) = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using
    Unitary.coe_star_mul_self (Matrix.isHermitian_iff_isSymm.mpr hM).eigenvectorUnitary

theorem posPart_add_negPart {M : Matrix ι ι ℝ} (hM : M.IsSymm) :
    posPart hM + negPart hM = M := by
  let hMH : M.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hM
  have hspec := hMH.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
    RCLike.ofReal_real_eq_id, Function.id_comp] at hspec
  rw [posPart_def, negPart_def, ← Matrix.add_mul, ← Matrix.mul_add]
  have hdiag : (Matrix.diagonal fun i ↦ max (hMH.eigenvalues i) 0) +
      (Matrix.diagonal fun i ↦ min (hMH.eigenvalues i) 0) = Matrix.diagonal hMH.eigenvalues := by
    ext i j
    by_cases hij : i = j <;> simp [Matrix.diagonal, hij, max_add_min]
  change (hMH.eigenvectorUnitary : Matrix ι ι ℝ) *
    ((Matrix.diagonal fun i ↦ max (hMH.eigenvalues i) 0) +
      Matrix.diagonal fun i ↦ min (hMH.eigenvalues i) 0) *
    (hMH.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ = M
  rw [hdiag, ← hspec]

theorem isSymm_posPart {M : Matrix ι ι ℝ} (hM : M.IsSymm) : (posPart hM).IsSymm := by
  rw [Matrix.IsSymm, posPart_def, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.diagonal_transpose, Matrix.mul_assoc]

theorem isSymm_negPart {M : Matrix ι ι ℝ} (hM : M.IsSymm) : (negPart hM).IsSymm := by
  rw [Matrix.IsSymm, negPart_def, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.diagonal_transpose, Matrix.mul_assoc]

theorem posSemidef_posPart {M : Matrix ι ι ℝ} (hM : M.IsSymm) :
    (posPart hM).PosSemidef := by
  rw [posPart_def, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact (Matrix.PosSemidef.diagonal fun i ↦ le_max_right _ _).mul_mul_conjTranspose_same _

theorem posSemidef_neg_negPart {M : Matrix ι ι ℝ} (hM : M.IsSymm) :
    (-negPart hM).PosSemidef := by
  have hneg : -negPart hM =
      ((Matrix.isHermitian_iff_isSymm.mpr hM).eigenvectorUnitary : Matrix ι ι ℝ) *
        Matrix.diagonal (fun i ↦ -min ((Matrix.isHermitian_iff_isSymm.mpr hM).eigenvalues i) 0) *
        ((Matrix.isHermitian_iff_isSymm.mpr hM).eigenvectorUnitary : Matrix ι ι ℝ)ᴴ := by
    rw [negPart_def, Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.neg_mul,
      ← Matrix.mul_neg, ← Matrix.diagonal_neg]
  rw [hneg]
  exact (Matrix.PosSemidef.diagonal fun i ↦ neg_nonneg.mpr (min_le_right _ _))
    |>.mul_mul_conjTranspose_same _

theorem trace_posPart {M : Matrix ι ι ℝ} (hM : M.IsSymm) :
    (posPart hM).trace = posEigenvalueSum M := by
  let hMH : M.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hM
  rw [posPart_def, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    eigenvectorUnitary_transpose_mul_self hM, Matrix.one_mul, Matrix.trace_diagonal,
    posEigenvalueSum_eq_sum_eigenvalues hM]
  change ∑ i, max (hMH.eigenvalues i) 0 =
    ∑ i ∈ Finset.univ.filter (fun i ↦ 0 < hMH.eigenvalues i), hMH.eigenvalues i
  rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
    (p := fun i : ι ↦ 0 < hMH.eigenvalues i)]
  have h1 : ∑ i ∈ Finset.univ.filter (fun i ↦ 0 < hMH.eigenvalues i),
      max (hMH.eigenvalues i) 0 =
      ∑ i ∈ Finset.univ.filter (fun i ↦ 0 < hMH.eigenvalues i), hMH.eigenvalues i :=
    Finset.sum_congr rfl fun i hi ↦ max_eq_left ((Finset.mem_filter.mp hi).2).le
  have h2 : ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ 0 < hMH.eigenvalues i),
      max (hMH.eigenvalues i) 0 = 0 :=
    Finset.sum_eq_zero fun i hi ↦ max_eq_right (not_lt.mp (Finset.mem_filter.mp hi).2)
  rw [h1, h2, add_zero]

theorem posPart_mul_negPart {M : Matrix ι ι ℝ} (hM : M.IsSymm) :
    posPart hM * negPart hM = 0 := by
  let hMH : M.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hM
  set U : Matrix ι ι ℝ := (hMH.eigenvectorUnitary : Matrix ι ι ℝ)
  have hUTU : Uᵀ * U = 1 := eigenvectorUnitary_transpose_mul_self hM
  calc
    posPart hM * negPart hM
      = U * (Matrix.diagonal (fun i ↦ max (hMH.eigenvalues i) 0) *
          ((Uᵀ * U) * (Matrix.diagonal (fun i ↦ min (hMH.eigenvalues i) 0) * Uᵀ))) := by
          rw [posPart_def, negPart_def]
          simp only [U, Matrix.mul_assoc]
    _ = U * (Matrix.diagonal (fun i ↦ max (hMH.eigenvalues i) 0) *
          Matrix.diagonal (fun i ↦ min (hMH.eigenvalues i) 0)) * Uᵀ := by
          rw [hUTU, Matrix.one_mul]
          simp only [Matrix.mul_assoc]
    _ = 0 := by
          rw [Matrix.diagonal_mul_diagonal]
          have h0 : (fun i ↦ max (hMH.eigenvalues i) 0 * min (hMH.eigenvalues i) 0) = 0 := by
            ext i
            rcases le_total (hMH.eigenvalues i) 0 with hle | hge
            · simp [max_eq_right hle]
            · simp [min_eq_right hge]
          rw [h0]
          simp

theorem negPart_mul_posPart {M : Matrix ι ι ℝ} (hM : M.IsSymm) :
    negPart hM * posPart hM = 0 := by
  rw [← (isSymm_posPart hM).eq, ← (isSymm_negPart hM).eq, ← Matrix.transpose_mul,
    posPart_mul_negPart hM, Matrix.transpose_zero]

/-- The range of `posPart hM` lies in the kernel of `negPart hM`. -/
theorem range_posPart_le_ker_negPart {M : Matrix ι ι ℝ} (hM : M.IsSymm) :
    LinearMap.range (Matrix.toEuclideanLin (posPart hM)) ≤
      LinearMap.ker (Matrix.toEuclideanLin (negPart hM)) := by
  rintro _ ⟨v, rfl⟩
  rw [LinearMap.mem_ker, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
    negPart_mul_posPart hM, map_zero, LinearMap.zero_apply]

/-- The ranges of `posPart hM` and `negPart hM` on `EuclideanSpace ℝ ι` are orthogonal. -/
theorem range_posPart_ortho_range_negPart {M : Matrix ι ι ℝ} (hM : M.IsSymm) :
    ∀ x ∈ LinearMap.range (Matrix.toEuclideanLin (posPart hM)),
      ∀ y ∈ LinearMap.range (Matrix.toEuclideanLin (negPart hM)), ⟪x, y⟫_ℝ = 0 := by
  rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩
  have hQsym : (Matrix.toEuclideanLin (posPart hM)).IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr
      (Matrix.isHermitian_iff_isSymm.mpr (isSymm_posPart hM))
  rw [hQsym u _, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
    posPart_mul_negPart hM, map_zero, LinearMap.zero_apply, inner_zero_right]

/-- Composing `Matrix.toEuclideanLin M` on the right with orthogonal projection onto the range of
`posPart hM` recovers `Matrix.toEuclideanLin (posPart hM)`. -/
theorem toEuclideanLin_comp_starProjection_range_posPart {M : Matrix ι ι ℝ} (hM : M.IsSymm) :
    (Matrix.toEuclideanLin M).comp
      (LinearMap.range (Matrix.toEuclideanLin (posPart hM))).starProjection.toLinearMap =
      Matrix.toEuclideanLin (posPart hM) := by
  set Q := Matrix.toEuclideanLin (posPart hM)
  set R := Matrix.toEuclideanLin (negPart hM)
  set K := LinearMap.range Q
  have hQsym : Q.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr
      (Matrix.isHermitian_iff_isSymm.mpr (isSymm_posPart hM))
  have hMQR : Matrix.toEuclideanLin M = Q + R := by
    rw [← posPart_add_negPart hM, map_add]
  ext x : 1
  dsimp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe]
  rw [hMQR, LinearMap.add_apply]
  have hR0 : R (K.starProjection x) = 0 :=
    range_posPart_le_ker_negPart hM (Submodule.starProjection_apply_mem K x)
  have hQdiff : Q (x - K.starProjection x) = 0 := by
    have horth := Submodule.sub_starProjection_mem_orthogonal (K := K) x
    have hself : ⟪Q (x - K.starProjection x), Q (x - K.starProjection x)⟫_ℝ = 0 := by
      rw [hQsym (x - K.starProjection x) (Q (x - K.starProjection x))]
      exact (Submodule.mem_orthogonal' K _).mp horth _ (LinearMap.mem_range_self Q _)
    exact inner_self_eq_zero.mp hself
  rw [map_sub, sub_eq_zero] at hQdiff
  rw [hR0, add_zero, ← hQdiff]

/-- When every negative eigenvalue of a symmetric matrix `M` equals `-1`, the linear operator
`Matrix.toEuclideanLin (-negPart hM)` is the orthogonal projection onto the range of
`negPart hM`. -/
theorem toEuclideanLin_neg_negPart_eq_starProjection {M : Matrix ι ι ℝ} (hM : M.IsSymm)
    (hneg : ∀ μ : ℝ, μ < 0 →
      Module.End.HasEigenvalue (Matrix.toEuclideanLin M) μ → μ = -1) :
    Matrix.toEuclideanLin (-negPart hM) =
      (LinearMap.range (Matrix.toEuclideanLin (negPart hM))).starProjection.toLinearMap := by
  let hMH : M.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hM
  set U : Matrix ι ι ℝ := (hMH.eigenvectorUnitary : Matrix ι ι ℝ)
  have hUTU : Uᵀ * U = 1 := eigenvectorUnitary_transpose_mul_self hM
  set d : ι → ℝ := fun i ↦ -min (hMH.eigenvalues i) 0
  have hd_idem : d * d = d := by
    ext i
    simp only [Pi.mul_apply, d]
    rcases lt_or_ge (hMH.eigenvalues i) 0 with hlt | hge
    · have heq : hMH.eigenvalues i = -1 :=
        hneg _ hlt ((hasEigenvalue_toEuclideanLin_iff_exists_eigenvalues hM).mpr ⟨i, rfl⟩)
      rw [heq]
      norm_num
    · rw [min_eq_right hge]
      norm_num
  have hP_eq : -negPart hM = U * Matrix.diagonal d * Uᵀ := by
    rw [negPart_def, ← Matrix.neg_mul, ← Matrix.mul_neg, ← Matrix.diagonal_neg]
  have hP_idem : (-negPart hM) * (-negPart hM) = -negPart hM := by
    calc
      (-negPart hM) * (-negPart hM)
        = U * (Matrix.diagonal d * ((Uᵀ * U) * (Matrix.diagonal d * Uᵀ))) := by
            rw [hP_eq]
            simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal d * Matrix.diagonal d) * Uᵀ := by
            rw [hUTU, Matrix.one_mul]
            simp only [Matrix.mul_assoc]
      _ = -negPart hM := by
            rw [Matrix.diagonal_mul_diagonal, ← Pi.mul_def, hd_idem, ← hP_eq]
  set P := Matrix.toEuclideanLin (-negPart hM)
  have hPsym : P.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr
      (Matrix.isHermitian_iff_isSymm.mpr (isSymm_negPart hM).neg)
  have hP2 : ∀ v, P (P v) = P v := fun v ↦ by
    rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, hP_idem]
  ext x : 1
  dsimp only [ContinuousLinearMap.coe_coe]
  symm
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ⟨-x, by simp [P]⟩ ?_
  rintro _ ⟨u, rfl⟩
  have hneg_apply : Matrix.toEuclideanLin (negPart hM) u = -P u := by
    simp [P]
  rw [hneg_apply, inner_neg_right, ← hPsym (x - P x) u, map_sub, hP2 x, sub_self,
    inner_zero_left, neg_zero]

end SpectralParts

/-! ### Positive semidefinite matrices with vanishing diagonal entries -/

section PosSemidefZeroDiag

variable {ι : Type*} [Finite ι]

/-- If a positive semidefinite real matrix `Q` has `Q i i = 0`, then its `i`-th row and `i`-th
column both vanish. -/
theorem posSemidef_apply_eq_zero_of_diag_eq_zero {Q : Matrix ι ι ℝ}
    (hQ : Q.PosSemidef) {i : ι} (hii : Q i i = 0) (j : ι) :
    Q i j = 0 ∧ Q j i = 0 := by
  let _ := Fintype.ofFinite ι
  classical
  have hquad : star (Pi.single i (1 : ℝ)) ⬝ᵥ (Q *ᵥ Pi.single i (1 : ℝ)) = 0 := by
    simpa [Matrix.mulVec_single] using hii
  have hcol : Q *ᵥ Pi.single i (1 : ℝ) = 0 := hQ.dotProduct_mulVec_zero_iff.mp hquad
  have hji : Q j i = 0 := by
    simpa [Matrix.mulVec_single] using congrFun hcol j
  have hij : Q i j = 0 := by
    have hsym := congrArg (fun A ↦ A j i) hQ.isHermitian.eq
    simpa [hji] using hsym
  exact ⟨hij, hji⟩

/-- If a positive semidefinite real matrix `Q` has zero diagonal on a subset `C`, then its principal
submatrix on `C` is zero. -/
theorem posSemidef_submatrix_eq_zero_of_diag_eq_zero {Q : Matrix ι ι ℝ}
    (hQ : Q.PosSemidef) {C : Set ι} (hC : ∀ i : C, Q i.1 i.1 = 0) :
    Q.submatrix (Subtype.val : C → ι) (Subtype.val : C → ι) = 0 := by
  ext i j
  exact (posSemidef_apply_eq_zero_of_diag_eq_zero hQ (hC i) j.1).1

/-- A hollow real matrix `A` whose negation `-A` is positive semidefinite must be zero. -/
theorem eq_zero_of_neg_posSemidef_of_diag_eq_zero {A : Matrix ι ι ℝ}
    (hA : (-A).PosSemidef) (hdiag : ∀ i, A i i = 0) : A = 0 := by
  let _ := Fintype.ofFinite ι
  have htr : (-A).trace = 0 := by
    simp [Matrix.trace, hdiag]
  exact neg_eq_zero.mp (hA.trace_eq_zero_iff.mp htr)

end PosSemidefZeroDiag

/-! ### Support-graph connected components and block decomposition -/

section SupportComponents

/-- Reflexive transitive closure of the relation `M a b ≠ 0` on matrix indices. -/
def supportRel {ι : Type*} (M : Matrix ι ι ℝ) (i j : ι) : Prop :=
  Relation.ReflTransGen (fun a b ↦ M a b ≠ 0) i j

theorem supportRel_def {ι : Type*} (M : Matrix ι ι ℝ) (i j : ι) :
    supportRel M i j = Relation.ReflTransGen (fun a b ↦ M a b ≠ 0) i j := by
  rfl

@[simp, grind =]
theorem supportRel_iff {ι : Type*} (M : Matrix ι ι ℝ) (i j : ι) :
    supportRel M i j ↔ Relation.ReflTransGen (fun a b ↦ M a b ≠ 0) i j := by
  rfl

theorem supportRel_refl {ι : Type*} (M : Matrix ι ι ℝ) (i : ι) : supportRel M i i :=
  Relation.ReflTransGen.refl

theorem supportRel_of_ne_zero {ι : Type*} {M : Matrix ι ι ℝ} {i j : ι} (h : M i j ≠ 0) :
    supportRel M i j :=
  Relation.ReflTransGen.single h

theorem supportRel_trans {ι : Type*} {M : Matrix ι ι ℝ} {i j k : ι}
    (h1 : supportRel M i j) (h2 : supportRel M j k) : supportRel M i k :=
  h1.trans h2

theorem supportRel_symm {ι : Type*} {M : Matrix ι ι ℝ} (hM : M.IsSymm) {i j : ι}
    (h : supportRel M i j) : supportRel M j i := by
  rw [supportRel_iff] at h
  induction h with
  | refl => exact supportRel_refl M i
  | @tail a b _ hab ih =>
    have hba : M b a ≠ 0 := by rwa [hM.apply a b]
    exact supportRel_trans (supportRel_of_ne_zero hba) ih

theorem equivalence_supportRel {ι : Type*} {M : Matrix ι ι ℝ} (hM : M.IsSymm) :
    Equivalence (supportRel M) :=
  ⟨supportRel_refl M, fun h ↦ supportRel_symm hM h, fun h1 h2 ↦ supportRel_trans h1 h2⟩

/-- Setoid of support-graph connected components of a symmetric matrix `M`. -/
def supportSetoid {ι : Type*} {M : Matrix ι ι ℝ} (hM : M.IsSymm) : Setoid ι :=
  ⟨supportRel M, equivalence_supportRel hM⟩

theorem supportSetoid_def {ι : Type*} {M : Matrix ι ι ℝ} (hM : M.IsSymm) :
    supportSetoid hM = ⟨supportRel M, equivalence_supportRel hM⟩ := by rfl

@[simp]
theorem supportSetoid_r_iff {ι : Type*} {M : Matrix ι ι ℝ} (hM : M.IsSymm) (i j : ι) :
    (supportSetoid hM).r i j ↔ supportRel M i j := by rfl

noncomputable instance instFintypeSupportQuotient {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ}
    (hM : M.IsSymm) : Fintype (Quotient (supportSetoid hM)) :=
  @Quotient.fintype ι _ (supportSetoid hM) (fun _ _ ↦ Classical.propDecidable _)

noncomputable instance instDecidableEqSupportQuotient {ι : Type*} {M : Matrix ι ι ℝ}
    (hM : M.IsSymm) : DecidableEq (Quotient (supportSetoid hM)) :=
  @Quotient.decidableEq ι (supportSetoid hM) (fun _ _ ↦ Classical.propDecidable _)

/-- Entries between indices not related by `supportRel M` vanish. -/
theorem apply_eq_zero_of_not_supportRel {ι : Type*} {M : Matrix ι ι ℝ} {i j : ι}
    (h : ¬ supportRel M i j) : M i j = 0 := by
  by_contra hne
  exact h (supportRel_of_ne_zero hne)

/-- Entries between distinct `supportSetoid` equivalence classes vanish. -/
theorem apply_eq_zero_of_quotient_ne {ι : Type*} {M : Matrix ι ι ℝ} (hM : M.IsSymm) {i j : ι}
    (h : Quotient.mk (supportSetoid hM) i ≠ Quotient.mk (supportSetoid hM) j) :
    M i j = 0 :=
  apply_eq_zero_of_not_supportRel fun hij ↦ h (Quotient.sound hij)

/-- If `q ≥ 0` satisfies `|M| *ᵥ q ≤ q` and `q i = 0`, then `q` vanishes on the entire `supportRel`
reachability set of `i`. -/
theorem eq_zero_of_supportRel_of_absMatrix_mulVec_le {ι : Type*} [Fintype ι]
    {M : Matrix ι ι ℝ} {q : ι → ℝ} (hq_nn : ∀ k, 0 ≤ q k) (hq_le : absMatrix M *ᵥ q ≤ q)
    {i j : ι} (hi : q i = 0) (hij : supportRel M i j) : q j = 0 := by
  rw [supportRel_iff] at hij
  induction hij with
  | refl => exact hi
  | @tail b c _ hbc ih =>
    have hsum_le : ∑ k : ι, |M b k| * q k ≤ 0 := by
      simpa [Matrix.mulVec, dotProduct, ih] using hq_le b
    have hsum_nn : 0 ≤ ∑ k : ι, |M b k| * q k :=
      Finset.sum_nonneg fun k _ ↦ mul_nonneg (abs_nonneg _) (hq_nn k)
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
      mul_nonneg (abs_nonneg (M b k)) (hq_nn k)).mp (le_antisymm hsum_le hsum_nn) c
      (Finset.mem_univ c)
    exact (mul_eq_zero.mp hterm).resolve_left (abs_ne_zero.mpr hbc)

/-! ### Block eigenvectors via zero-extension -/

/-- Zero-extension of an eigenvector of a principal submatrix `M.submatrix Subtype.val Subtype.val`
on a subset `C` with no outgoing column entries (`∀ i ∉ C, ∀ j ∈ C, M i j = 0`) is an eigenvector
of `M` with the same eigenvalue. -/
theorem mulVec_extend_submatrix_eq_smul {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ}
    {C : Set ι} [Fintype C] (h_closed : ∀ i ∉ C, ∀ j ∈ C, M i j = 0) {v : C → ℝ} {μ : ℝ}
    (hv : (M.submatrix (Subtype.val : C → ι) (Subtype.val : C → ι)) *ᵥ v = μ • v) :
    M *ᵥ Function.extend (Subtype.val : C → ι) v 0 =
      μ • Function.extend (Subtype.val : C → ι) v 0 := by
  classical
  set u : ι → ℝ := Function.extend (Subtype.val : C → ι) v 0
  have hu_mem : ∀ x : C, u x.1 = v x := fun x ↦ Subtype.val_injective.extend_apply v 0 x
  have hu_notMem : ∀ j ∉ C, u j = 0 := fun j hj ↦
    Function.extend_apply' _ _ _ fun ⟨x, hx⟩ ↦ hj (hx ▸ x.2)
  ext i
  by_cases hi : i ∈ C
  · have hrow := congrFun hv ⟨i, hi⟩
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply,
      Pi.smul_apply, smul_eq_mul] at hrow ⊢
    rw [hu_mem ⟨i, hi⟩, ← hrow]
    rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := (· ∈ C))]
    have hzero : ∑ j ∈ Finset.univ.filter (fun j ↦ j ∉ C), M i j * u j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by rw [hu_notMem j (Finset.mem_filter.mp hj).2, mul_zero]
    rw [hzero, add_zero]
    refine Finset.sum_bij (fun j hj ↦ ⟨j, (Finset.mem_filter.mp hj).2⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro a _ b _ hab; exact congrArg Subtype.val hab
    · intro x _; exact ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩, Subtype.ext rfl⟩
    · intro j hj; rw [hu_mem ⟨j, (Finset.mem_filter.mp hj).2⟩]
  · simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, hu_notMem i hi, mul_zero]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hj : j ∈ C
    · rw [h_closed i hi j hj, zero_mul]
    · rw [hu_notMem j hj, mul_zero]

/-- Every eigenvalue of a block-isolated principal submatrix is an eigenvalue of `M`. -/
theorem hasEigenvalue_of_submatrix {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ}
    {C : Set ι} [Fintype C] (h_closed : ∀ i ∉ C, ∀ j ∈ C, M i j = 0) {μ : ℝ}
    (hμ : Module.End.HasEigenvalue
      (Matrix.toEuclideanLin (M.submatrix (Subtype.val : C → ι) (Subtype.val : C → ι))) μ) :
    Module.End.HasEigenvalue (Matrix.toEuclideanLin M) μ := by
  obtain ⟨v, hv_ne, hv_eq⟩ := hasEigenvalue_toEuclideanLin_iff.mp hμ
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hv_ne
  refine hasEigenvalue_toEuclideanLin_iff.mpr
    ⟨Function.extend (Subtype.val : C → ι) v 0, ?_, mulVec_extend_submatrix_eq_smul h_closed hv_eq⟩
  intro h0
  have hx0 := congrFun h0 x.1
  rw [Subtype.val_injective.extend_apply v 0 x] at hx0
  exact hx hx0

/-- Every eigenvalue of the principal submatrix on a `supportSetoid` equivalence class `c` is an
eigenvalue of `M`. -/
theorem hasEigenvalue_of_supportClass_submatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsSymm) (c : Quotient (supportSetoid hM)) {μ : ℝ}
    (hμ : Module.End.HasEigenvalue
      (Matrix.toEuclideanLin
        (M.submatrix (Subtype.val : {x // Quotient.mk (supportSetoid hM) x = c} → ι)
          (Subtype.val : {x // Quotient.mk (supportSetoid hM) x = c} → ι))) μ) :
    Module.End.HasEigenvalue (Matrix.toEuclideanLin M) μ :=
  hasEigenvalue_of_submatrix (C := {x | Quotient.mk (supportSetoid hM) x = c})
    (fun _ hi _ hj ↦ apply_eq_zero_of_quotient_ne hM (hj ▸ hi)) hμ

/-! ### Isolated vs. non-isolated equivalence classes -/

/-- An isolated vertex `i` (`∀ j, M i j = 0`) is `supportRel`-related only to itself. -/
theorem supportRel_iff_eq_of_forall_eq_zero {ι : Type*} {M : Matrix ι ι ℝ} {i : ι}
    (hi : ∀ j, M i j = 0) {k : ι} :
    supportRel M i k ↔ k = i := by
  refine ⟨fun hik ↦ ?_, fun h ↦ h ▸ supportRel_refl M i⟩
  rw [supportRel_iff] at hik
  induction hik with
  | refl => rfl
  | @tail b d _ hbd ih =>
    subst ih
    exact (hbd (hi d)).elim

/-- The `supportSetoid` equivalence class of an isolated vertex is a singleton. -/
@[instance_reducible]
def uniqueSupportClassOfForallEqZero {ι : Type*} {M : Matrix ι ι ℝ} (hM : M.IsSymm) {i : ι}
    (hi : ∀ j, M i j = 0) :
    Unique {x : ι // Quotient.mk (supportSetoid hM) x = Quotient.mk (supportSetoid hM) i} where
  default := ⟨i, rfl⟩
  uniq x := Subtype.ext <| (supportRel_iff_eq_of_forall_eq_zero hi).mp <|
    supportRel_symm hM (Quotient.exact x.2)

/-- The principal submatrix on the equivalence class of an isolated vertex is `0`. -/
theorem submatrix_supportClass_eq_zero_of_forall_eq_zero {ι : Type*} {M : Matrix ι ι ℝ}
    (hM : M.IsSymm) {i : ι} (hi : ∀ j, M i j = 0) :
    M.submatrix
      (Subtype.val :
        {x : ι // Quotient.mk (supportSetoid hM) x = Quotient.mk (supportSetoid hM) i} → ι)
      (Subtype.val :
        {x : ι // Quotient.mk (supportSetoid hM) x = Quotient.mk (supportSetoid hM) i} → ι) =
      0 := by
  let u := uniqueSupportClassOfForallEqZero hM hi
  ext a b
  rw [u.uniq a]
  exact hi b.1

/-- Predicate stating that a `supportSetoid` equivalence class `c` contains a vertex with at least
one nonzero incident entry in `M`. -/
def IsNonIsolatedSupportClass {ι : Type*} {M : Matrix ι ι ℝ} (hM : M.IsSymm)
    (c : Quotient (supportSetoid hM)) : Prop :=
  ∃ x : {x : ι // Quotient.mk (supportSetoid hM) x = c}, ∃ j : ι, M x.1 j ≠ 0

theorem isNonIsolatedSupportClass_def {ι : Type*} {M : Matrix ι ι ℝ} (hM : M.IsSymm)
    (c : Quotient (supportSetoid hM)) :
    IsNonIsolatedSupportClass hM c =
      ∃ x : {x : ι // Quotient.mk (supportSetoid hM) x = c}, ∃ j : ι, M x.1 j ≠ 0 := by rfl

@[simp, grind =]
theorem isNonIsolatedSupportClass_iff {ι : Type*} {M : Matrix ι ι ℝ} (hM : M.IsSymm)
    (c : Quotient (supportSetoid hM)) :
    IsNonIsolatedSupportClass hM c ↔
      ∃ x : {x : ι // Quotient.mk (supportSetoid hM) x = c}, ∃ j : ι, M x.1 j ≠ 0 := by rfl

noncomputable instance instDecidablePredIsNonIsolatedSupportClass {ι : Type*} {M : Matrix ι ι ℝ}
    (hM : M.IsSymm) : DecidablePred (IsNonIsolatedSupportClass hM) :=
  fun _ ↦ Classical.propDecidable _

/-- If an equivalence class `c` is not non-isolated, its principal submatrix is `0`. -/
theorem submatrix_supportClass_eq_zero_of_not_isNonIsolatedSupportClass {ι : Type*}
    {M : Matrix ι ι ℝ} (hM : M.IsSymm) {c : Quotient (supportSetoid hM)}
    (hc : ¬ IsNonIsolatedSupportClass hM c) :
    M.submatrix (Subtype.val : {x : ι // Quotient.mk (supportSetoid hM) x = c} → ι)
      (Subtype.val : {x : ι // Quotient.mk (supportSetoid hM) x = c} → ι) = 0 := by
  ext a b
  by_contra hne
  exact hc ⟨a, b.1, hne⟩

/-- Every non-isolated `supportSetoid` equivalence class of a symmetric hollow matrix has at least
two elements. -/
theorem nontrivial_of_isNonIsolatedSupportClass {ι : Type*} {M : Matrix ι ι ℝ} (hM : M.IsSymm)
    (hhol : ∀ i, M i i = 0) {c : Quotient (supportSetoid hM)}
    (hc : IsNonIsolatedSupportClass hM c) :
    Nontrivial {x : ι // Quotient.mk (supportSetoid hM) x = c} := by
  obtain ⟨x, j, hxj⟩ := hc
  have hjc : Quotient.mk (supportSetoid hM) j = c :=
    (Quotient.sound (supportRel_of_ne_zero hxj)).symm.trans x.2
  refine ⟨⟨x, ⟨j, hjc⟩, fun heq ↦ hxj ?_⟩⟩
  have hval : x.1 = j := congrArg Subtype.val heq
  rw [← hval, hhol x.1]

/-- Helper turning a `supportRel M` chain inside an equivalence class `c` into a quiver path in
`Matrix.toQuiver (absMatrix M_c)`. -/
private theorem nonempty_path_absMatrix_submatrix {ι : Type*} {M : Matrix ι ι ℝ} (hM : M.IsSymm)
    (c : Quotient (supportSetoid hM))
    (u v : {x : ι // Quotient.mk (supportSetoid hM) x = c}) :
    let A := absMatrix
      (M.submatrix (Subtype.val : {x : ι // Quotient.mk (supportSetoid hM) x = c} → ι)
        (Subtype.val : {x : ι // Quotient.mk (supportSetoid hM) x = c} → ι))
    @Nonempty (@Quiver.Path _ A.toQuiver u v) := by
  intro A
  let _ : Quiver {x : ι // Quotient.mk (supportSetoid hM) x = c} := A.toQuiver
  have huv : Relation.ReflTransGen (fun a b ↦ M a b ≠ 0) u.1 v.1 :=
    (supportRel_iff M u.1 v.1).mp (Quotient.exact (u.2.trans v.2.symm))
  suffices ∀ (w : ι) (hw : Relation.ReflTransGen (fun a b ↦ M a b ≠ 0) u.1 w)
      (hwc : Quotient.mk (supportSetoid hM) w = c),
      Nonempty (Quiver.Path u ⟨w, hwc⟩) from this v.1 huv v.2
  intro w hw
  induction hw with
  | refl => intro _; exact ⟨Quiver.Path.nil⟩
  | @tail a b hab hstep ih =>
    intro hbc
    have hac : Quotient.mk (supportSetoid hM) a = c :=
      (Quotient.sound ((supportRel_iff M u.1 a).mpr hab)).symm.trans u.2
    obtain ⟨p⟩ := ih hac
    exact ⟨p.cons (PLift.up (abs_pos.mpr hstep))⟩

/-- For every non-isolated equivalence class `c` of a symmetric matrix `M`, the entrywise absolute
value of the principal block `M_c` is irreducible. -/
theorem isIrreducible_absMatrix_submatrix_of_isNonIsolatedSupportClass {ι : Type*}
    {M : Matrix ι ι ℝ} (hM : M.IsSymm) {c : Quotient (supportSetoid hM)}
    (hc : IsNonIsolatedSupportClass hM c) :
    (absMatrix
      (M.submatrix (Subtype.val : {x : ι // Quotient.mk (supportSetoid hM) x = c} → ι)
        (Subtype.val : {x : ι // Quotient.mk (supportSetoid hM) x = c} → ι))).IsIrreducible := by
  set C_c := {x : ι // Quotient.mk (supportSetoid hM) x = c}
  set A := absMatrix (M.submatrix (Subtype.val : C_c → ι) (Subtype.val : C_c → ι))
  obtain ⟨x, j, hxj⟩ := hc
  have hjc : Quotient.mk (supportSetoid hM) j = c :=
    (Quotient.sound (supportRel_of_ne_zero hxj)).symm.trans x.2
  let y : C_c := ⟨j, hjc⟩
  refine ⟨nonneg_absMatrix _, ?_⟩
  let _ : Quiver C_c := A.toQuiver
  intro u v
  obtain ⟨p1⟩ := nonempty_path_absMatrix_submatrix hM c u x
  obtain ⟨p2⟩ := nonempty_path_absMatrix_submatrix hM c y v
  have he : 0 < A x y := abs_pos.mpr hxj
  let q : Quiver.Path u v := (p1.cons (PLift.up he)).comp p2
  exact ⟨q, by simp [q, Quiver.Path.length_comp]⟩

/-- For every non-isolated equivalence class `c` of an entrywise nonpositive symmetric matrix `M`,
the negated principal block `-M_c` is irreducible. -/
theorem isIrreducible_neg_submatrix_of_isNonIsolatedSupportClass {ι : Type*} {M : Matrix ι ι ℝ}
    (hM : M.IsSymm) (hnonpos : ∀ i j, M i j ≤ 0) {c : Quotient (supportSetoid hM)}
    (hc : IsNonIsolatedSupportClass hM c) :
    (-(M.submatrix (Subtype.val : {x : ι // Quotient.mk (supportSetoid hM) x = c} → ι)
      (Subtype.val : {x : ι // Quotient.mk (supportSetoid hM) x = c} → ι))).IsIrreducible := by
  have heq : -(M.submatrix (Subtype.val : {x : ι // Quotient.mk (supportSetoid hM) x = c} → ι)
      (Subtype.val : {x : ι // Quotient.mk (supportSetoid hM) x = c} → ι)) = absMatrix
      (M.submatrix (Subtype.val : {x : ι // Quotient.mk (supportSetoid hM) x = c} → ι)
        (Subtype.val : {x : ι // Quotient.mk (supportSetoid hM) x = c} → ι)) :=
    (absMatrix_eq_neg_of_nonpos
      fun (a b : {x : ι // Quotient.mk (supportSetoid hM) x = c}) ↦ hnonpos a.1 b.1).symm
  rw [heq]
  exact isIrreducible_absMatrix_submatrix_of_isNonIsolatedSupportClass hM hc

/-! ### Block-diagonal characteristic polynomial and multiplicity additivity -/

/-- Reindexing a symmetric matrix `M` along `Equiv.sigmaFiberEquiv` of
`Quotient.mk (supportSetoid hM)` produces the block-diagonal matrix of its support blocks. -/
theorem submatrix_sigmaFiberEquiv_eq_blockDiagonal' {ι : Type*} {M : Matrix ι ι ℝ}
    (hM : M.IsSymm) :
    let e := Equiv.sigmaFiberEquiv (Quotient.mk (supportSetoid hM))
    M.submatrix e e =
      Matrix.blockDiagonal' fun c : Quotient (supportSetoid hM) ↦
        M.submatrix (Subtype.val : {x : ι // Quotient.mk (supportSetoid hM) x = c} → ι)
          (Subtype.val : {x : ι // Quotient.mk (supportSetoid hM) x = c} → ι) := by
  intro e
  ext ⟨c₁, x₁⟩ ⟨c₂, x₂⟩
  by_cases hc : c₁ = c₂
  · subst hc
    simp [e, Matrix.blockDiagonal'_apply_eq]
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ hc]
    have hne : Quotient.mk (supportSetoid hM) (e ⟨c₁, x₁⟩) ≠
        Quotient.mk (supportSetoid hM) (e ⟨c₂, x₂⟩) := by simp [e, x₁.2, x₂.2, hc]
    exact apply_eq_zero_of_quotient_ne hM hne

section BlockCharpoly

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem rootMultiplicity_finset_prod {α : Type*} (s : Finset α) (f : α → Polynomial ℝ)
    (hf : ∀ a ∈ s, f a ≠ 0) (μ : ℝ) :
    (∏ a ∈ s, f a).rootMultiplicity μ = ∑ a ∈ s, (f a).rootMultiplicity μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa : f a ≠ 0 := hf a (Finset.mem_insert_self a s)
    have hprod : ∏ b ∈ s, f b ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)
    rw [Finset.prod_insert ha, Polynomial.rootMultiplicity_mul (mul_ne_zero hfa hprod),
      Finset.sum_insert ha, ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)]

/-- The characteristic polynomial of a symmetric matrix `M` equals the product of the characteristic
polynomials of its `supportSetoid` diagonal blocks. -/
theorem charpoly_eq_prod_supportQuotient {M : Matrix ι ι ℝ} (hM : M.IsSymm) :
    M.charpoly =
      ∏ c : Quotient (supportSetoid hM),
        (M.submatrix (Subtype.val : {x : ι // Quotient.mk (supportSetoid hM) x = c} → ι)
          (Subtype.val : {x : ι // Quotient.mk (supportSetoid hM) x = c} → ι)).charpoly := by
  set Q := Quotient (supportSetoid hM)
  let e : Q ≃ Fin (Fintype.card Q) := Fintype.equivFin Q
  let b : ι → Fin (Fintype.card Q) := fun i ↦ e (Quotient.mk (supportSetoid hM) i)
  have hbt : M.BlockTriangular b := fun i j hlt ↦
    apply_eq_zero_of_quotient_ne hM fun heq ↦ hlt.ne (congrArg e heq).symm
  have hdet : M.charpoly = ∏ k : Fin (Fintype.card Q), (M.toSquareBlock b k).charpoly := by
    simp only [Matrix.charpoly, hbt.charmatrix.det_fintype, Matrix.charmatrix_toSquareBlock]
  rw [hdet, ← e.prod_comp]
  refine Finset.prod_congr rfl fun c _ ↦ ?_
  let efib : {x : ι // b x = e c} ≃ {x : ι // Quotient.mk (supportSetoid hM) x = c} :=
    Equiv.subtypeEquivRight fun x ↦ e.injective.eq_iff
  rw [← Matrix.charpoly_reindex efib]
  rfl

/-- For any scalar `μ`, the root multiplicity of `μ` in `M.charpoly` is the sum of its root
multiplicities across all `supportSetoid` diagonal blocks. -/
theorem rootMultiplicity_charpoly_eq_sum_supportQuotient {M : Matrix ι ι ℝ} (hM : M.IsSymm)
    (μ : ℝ) :
    M.charpoly.rootMultiplicity μ =
      ∑ c : Quotient (supportSetoid hM),
        ((M.submatrix (Subtype.val : {x : ι // Quotient.mk (supportSetoid hM) x = c} → ι)
          (Subtype.val : {x : ι // Quotient.mk (supportSetoid hM) x = c} → ι)).charpoly
          ).rootMultiplicity μ := by
  rw [charpoly_eq_prod_supportQuotient hM]
  exact rootMultiplicity_finset_prod Finset.univ _
    (fun _ _ ↦ (Matrix.charpoly_monic _).ne_zero) μ

/-- The multiplicity of `-1` as a root of `M.charpoly` equals the sum of its multiplicities over
the non-isolated `supportSetoid` equivalence classes. -/
theorem rootMultiplicity_neg_one_eq_sum_isNonIsolatedSupportClass {M : Matrix ι ι ℝ}
    (hM : M.IsSymm) :
    M.charpoly.rootMultiplicity (-1) =
      ∑ c ∈ Finset.univ.filter (IsNonIsolatedSupportClass hM),
        ((M.submatrix (Subtype.val : {x : ι // Quotient.mk (supportSetoid hM) x = c} → ι)
          (Subtype.val : {x : ι // Quotient.mk (supportSetoid hM) x = c} → ι)).charpoly
          ).rootMultiplicity (-1) := by
  rw [rootMultiplicity_charpoly_eq_sum_supportQuotient hM (-1),
    ← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
      (p := IsNonIsolatedSupportClass hM)]
  have hzero : ∑ c ∈ Finset.univ.filter (fun c ↦ ¬ IsNonIsolatedSupportClass hM c),
      ((M.submatrix (Subtype.val : {x : ι // Quotient.mk (supportSetoid hM) x = c} → ι)
        (Subtype.val : {x : ι // Quotient.mk (supportSetoid hM) x = c} → ι)).charpoly
        ).rootMultiplicity (-1) = 0 := by
    refine Finset.sum_eq_zero fun c hc ↦ ?_
    have hsub0 := submatrix_supportClass_eq_zero_of_not_isNonIsolatedSupportClass hM
      (Finset.mem_filter.mp hc).2
    rw [hsub0, Matrix.charpoly_zero]
    refine Polynomial.rootMultiplicity_eq_zero fun hroot ↦ ?_
    rw [Polynomial.IsRoot.def, Polynomial.eval_pow, Polynomial.eval_X] at hroot
    exact pow_ne_zero _ (by norm_num : (-1 : ℝ) ≠ 0) hroot
  rw [hzero, add_zero]

end BlockCharpoly

end SupportComponents

/-! ### Symmetric and general irreducible Perron--Frobenius helpers -/

section PerronFrobenius

/-- If `A` is entrywise nonnegative and `A *ᵥ u = r • u` with `u > 0`, then every real eigenvalue
`μ` of `A` satisfies `|μ| ≤ r`. -/
theorem abs_eigenvalue_le_of_pos_eigenvector {κ : Type*} [Fintype κ] {A : Matrix κ κ ℝ}
    (hAnn : ∀ i j, 0 ≤ A i j) {u : κ → ℝ} (hu : ∀ i, 0 < u i) {r : ℝ}
    (hAu : A *ᵥ u = r • u) {μ : ℝ} {w : κ → ℝ} (hw0 : w ≠ 0) (hAw : A *ᵥ w = μ • w) :
    |μ| ≤ r := by
  set aw : κ → ℝ := fun i ↦ |w i|
  have haw_nn : 0 ≤ aw := fun i ↦ abs_nonneg (w i)
  have haw_ne : aw ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hw0
    exact Function.ne_iff.mpr ⟨i, abs_ne_zero.mpr hi⟩
  have haw_le : |μ| • aw ≤ A *ᵥ aw := fun i ↦ by
    calc
      (|μ| • aw) i = |μ * w i| := by simp [aw, abs_mul]
      _ = |(A *ᵥ w) i| := by rw [hAw, Pi.smul_apply, smul_eq_mul]
      _ ≤ (absMatrix A *ᵥ aw) i := abs_mulVec_apply_le_absMatrix_mulVec A w i
      _ = (A *ᵥ aw) i := by rw [absMatrix_eq_self_of_nonneg hAnn]
  exact Matrix.le_of_smul_le_mulVec hAnn hu hAu.le haw_nn haw_ne haw_le

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- **Irreducible Perron--Frobenius unit-eigenvector package**: an irreducible real matrix `A` on a
nonempty finite index type admits a unique pair `(r, u)` consisting of an eigenvalue `r > 0` and a
strictly positive unit eigenvector `u` (`u ⬝ᵥ u = 1`, `A *ᵥ u = r • u`). Moreover, `r` is a simple
root of `A.charpoly` and bounds `|μ|` for every real eigenvalue `μ` of `A`. -/
theorem exists_unique_pos_unit_eigenvector_of_isIrreducible [Nonempty κ]
    {A : Matrix κ κ ℝ} (hAirr : A.IsIrreducible) :
    ∃ r : ℝ, 0 < r ∧ A.charpoly.rootMultiplicity r = 1 ∧
      (∀ (μ : ℝ) (w : κ → ℝ), w ≠ 0 → A *ᵥ w = μ • w → |μ| ≤ r) ∧
      ∃! u : κ → ℝ, (∀ i, 0 < u i) ∧ u ⬝ᵥ u = 1 ∧ A *ᵥ u = r • u ∧
        ∀ (r' : ℝ) (u' : κ → ℝ), (∀ i, 0 < u' i) → u' ⬝ᵥ u' = 1 →
          A *ᵥ u' = r' • u' → r' = r ∧ u' = u := by
  obtain ⟨r, hr_pos, v, hv_pos, hAv⟩ := hAirr.exists_mulVec_eq_smul
  have hvv_pos : 0 < v ⬝ᵥ v :=
    Finset.sum_pos (fun i _ ↦ mul_pos (hv_pos i) (hv_pos i)) Finset.univ_nonempty
  set s := Real.sqrt (v ⬝ᵥ v)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hvv_pos
  set u : κ → ℝ := s⁻¹ • v
  have hu_pos : ∀ i, 0 < u i := fun i ↦ mul_pos (inv_pos.mpr hs_pos) (hv_pos i)
  have hu_unit : u ⬝ᵥ u = 1 := by
    have hs2 : s * s = v ⬝ᵥ v := Real.mul_self_sqrt hvv_pos.le
    simp only [u, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    rw [← mul_assoc, ← mul_inv, hs2, inv_mul_cancel₀ hvv_pos.ne']
  have hAu : A *ᵥ u = r • u := by rw [Matrix.mulVec_smul, hAv, smul_comm]
  have huniq : ∀ (r' : ℝ) (u' : κ → ℝ), (∀ i, 0 < u' i) → u' ⬝ᵥ u' = 1 →
      A *ᵥ u' = r' • u' → r' = r ∧ u' = u := by
    intro r' u' hu'_pos hu'_unit hAu'
    obtain ⟨i₀⟩ := ‹Nonempty κ›
    have hu'0 : u' ≠ 0 := fun h ↦ (hu'_pos i₀).ne' (congrFun h i₀)
    have hr'_eq : r' = r :=
      hAirr.eq_of_mulVec_eq_smul_of_nonneg hu_pos hAu (fun i ↦ (hu'_pos i).le) hu'0 hAu'
    obtain ⟨c, hc_pos, rfl⟩ :=
      hAirr.exists_pos_eq_smul_of_mulVec_eq_smul hu_pos hAu (fun i ↦ (hu'_pos i).le) hu'0 hAu'
    have hc2 : c * c = 1 := by
      simpa [dotProduct_smul, smul_dotProduct, smul_eq_mul, hu_unit, mul_assoc] using hu'_unit
    have hc1 : c = 1 := by nlinarith
    exact ⟨hr'_eq, by simp [hc1]⟩
  refine ⟨r, hr_pos, hAirr.rootMultiplicity_charpoly_eq_one hu_pos hAu,
    fun μ w hw0 hAw ↦ abs_eigenvalue_le_of_pos_eigenvector hAirr.nonneg hu_pos hAu hw0 hAw,
    u, ⟨hu_pos, hu_unit, hAu, huniq⟩, ?_⟩
  rintro u' ⟨hu'_pos, hu'_unit, hAu', -⟩
  exact (huniq r u' hu'_pos hu'_unit hAu').2

/-- Symmetric specialization of the irreducible Perron--Frobenius helper: for symmetric irreducible
`A` on a nonempty finite index type, the Perron root `r > 0` has a unique positive unit eigenvector
`u`, satisfies `|λ_i| ≤ r` for all spectral eigenvalues `λ_i` of `A`, and appears with multiplicity
`1` in `(Matrix.isHermitian_iff_isSymm.mpr hAsym).eigenvalues`. -/
theorem exists_pos_unit_perron_of_isSymm_isIrreducible [Nonempty κ]
    {A : Matrix κ κ ℝ} (hAsym : A.IsSymm) (hAirr : A.IsIrreducible) :
    ∃ r : ℝ, 0 < r ∧
      (Finset.univ.filter fun i ↦
        (Matrix.isHermitian_iff_isSymm.mpr hAsym).eigenvalues i = r).card = 1 ∧
      (∀ i : κ, |(Matrix.isHermitian_iff_isSymm.mpr hAsym).eigenvalues i| ≤ r) ∧
      ∃! u : κ → ℝ, (∀ i, 0 < u i) ∧ u ⬝ᵥ u = 1 ∧ A *ᵥ u = r • u := by
  obtain ⟨r, hr_pos, hmult, hbound, u, ⟨hu_pos, hu_unit, hAu, huniq⟩, _⟩ :=
    exists_unique_pos_unit_eigenvector_of_isIrreducible hAirr
  refine ⟨r, hr_pos, ?_, ?_, u, ⟨hu_pos, hu_unit, hAu⟩, ?_⟩
  · rw [card_filter_eigenvalues_eq_rootMultiplicity hAsym r, hmult]
  · intro i
    have heig : Module.End.HasEigenvalue (Matrix.toEuclideanLin A)
        ((Matrix.isHermitian_iff_isSymm.mpr hAsym).eigenvalues i) :=
      (hasEigenvalue_toEuclideanLin_iff_exists_eigenvalues hAsym).mpr ⟨i, rfl⟩
    obtain ⟨w, hw0, hAw⟩ := hasEigenvalue_toEuclideanLin_iff.mp heig
    exact hbound _ w hw0 hAw
  · rintro u' ⟨hu'_pos, hu'_unit, hAu'⟩
    exact (huniq r u' hu'_pos hu'_unit hAu').2

end PerronFrobenius

/-! ### Diagonal sign switching -/

section Switching

/-- Irreducible block case of diagonal sign switching: if `B` is symmetric, hollow, `(absMatrix B)`
is irreducible on a nonempty finite index type, every negative eigenvalue of `B` equals `-1`, and
`q > 0` satisfies `absMatrix B *ᵥ q ≤ q`, then there exists `d : κ → {1, -1}` with
`diagonal d * B * diagonal d = -absMatrix B`. -/
private theorem exists_sign_diagonal_conj_eq_neg_absMatrix_of_isIrreducible
    {κ : Type*} [Fintype κ] [DecidableEq κ] [Nonempty κ] {B : Matrix κ κ ℝ}
    (hBsym : B.IsSymm) (hBhol : ∀ i, B i i = 0) (hBirr : (absMatrix B).IsIrreducible)
    (hBneg : ∀ μ : ℝ, μ < 0 →
      Module.End.HasEigenvalue (Matrix.toEuclideanLin B) μ → μ = -1)
    {q : κ → ℝ} (hq_pos : ∀ i, 0 < q i) (hq_le : absMatrix B *ᵥ q ≤ q) :
    ∃ d : κ → ℝ, (∀ i, d i = 1 ∨ d i = -1) ∧
      Matrix.diagonal d * B * Matrix.diagonal d = -absMatrix B := by
  set A := absMatrix B
  have hAsym : A.IsSymm := isSymm_absMatrix hBsym
  obtain ⟨r, -, y, hy_pos, hAy⟩ := hBirr.exists_mulVec_eq_smul
  have hqy_pos : 0 < q ⬝ᵥ y :=
    Finset.sum_pos (fun i _ ↦ mul_pos (hq_pos i) (hy_pos i)) Finset.univ_nonempty
  have hr_le_one : r ≤ 1 := by
    have h1 : r * (q ⬝ᵥ y) = (A *ᵥ q) ⬝ᵥ y := by
      calc
        r * (q ⬝ᵥ y) = q ⬝ᵥ (r • y) := by rw [dotProduct_smul, smul_eq_mul]
        _ = q ⬝ᵥ (A *ᵥ y) := by rw [hAy]
        _ = (Aᵀ *ᵥ q) ⬝ᵥ y := by rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
        _ = (A *ᵥ q) ⬝ᵥ y := by rw [hAsym.eq]
    have h2 : (A *ᵥ q) ⬝ᵥ y ≤ q ⬝ᵥ y :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hq_le i) (hy_pos i).le
    exact le_of_mul_le_mul_right (by linarith) hqy_pos
  obtain ⟨i₀⟩ := ‹Nonempty κ›
  have hB_ne : B ≠ 0 := by
    rintro rfl
    obtain ⟨k, hk_pos, hk_entry⟩ :=
      (Matrix.isIrreducible_iff_exists_pow_pos (nonneg_absMatrix 0)).mp hBirr i₀ i₀
    simp [zero_pow hk_pos.ne'] at hk_entry
  obtain ⟨μ, hμ_lt, hμ_eig⟩ := exists_neg_eigenvalue_of_ne_zero hBsym hBhol hB_ne
  rw [hBneg μ hμ_lt hμ_eig] at hμ_eig
  obtain ⟨x, hx_ne, hBx⟩ := hasEigenvalue_toEuclideanLin_iff.mp hμ_eig
  set ax : κ → ℝ := fun i ↦ |x i|
  have hax_nn : 0 ≤ ax := fun i ↦ abs_nonneg (x i)
  have hax_ne : ax ≠ 0 := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hx_ne
    exact Function.ne_iff.mpr ⟨j, abs_ne_zero.mpr hj⟩
  have hax_le : ax ≤ A *ᵥ ax := fun i ↦ by
    have hxi : (B *ᵥ x) i = -x i := by simpa using congrFun hBx i
    calc
      ax i = |-x i| := (abs_neg (x i)).symm
      _ = |(B *ᵥ x) i| := by rw [hxi]
      _ ≤ (A *ᵥ ax) i := abs_mulVec_apply_le_absMatrix_mulVec B x i
  have hyax_eq : y ⬝ᵥ (A *ᵥ ax) = r * (y ⬝ᵥ ax) := by
    calc
      y ⬝ᵥ (A *ᵥ ax) = (Aᵀ *ᵥ y) ⬝ᵥ ax := by rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
      _ = (A *ᵥ y) ⬝ᵥ ax := by rw [hAsym.eq]
      _ = (r • y) ⬝ᵥ ax := by rw [hAy]
      _ = r * (y ⬝ᵥ ax) := by rw [smul_dotProduct, smul_eq_mul]
  have hyax_pos : 0 < y ⬝ᵥ ax := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hax_ne
    exact Finset.sum_pos' (fun i _ ↦ mul_nonneg (hy_pos i).le (hax_nn i))
      ⟨j, Finset.mem_univ j, mul_pos (hy_pos j) ((hax_nn j).lt_of_ne' hj)⟩
  have hyax_le : y ⬝ᵥ ax ≤ y ⬝ᵥ (A *ᵥ ax) :=
    Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hax_le i) (hy_pos i).le
  have hr_ge_one : 1 ≤ r := by
    have hmul : 1 * (y ⬝ᵥ ax) ≤ r * (y ⬝ᵥ ax) := by linarith
    exact le_of_mul_le_mul_right hmul hyax_pos
  have hr_eq_one : r = 1 := le_antisymm hr_le_one hr_ge_one
  rw [hr_eq_one, one_mul] at hyax_eq
  have hAax : A *ᵥ ax = (1 : ℝ) • ax := by
    have hdiff : ∑ i : κ, y i * ((A *ᵥ ax) i - ax i) = 0 := by
      have : y ⬝ᵥ (A *ᵥ ax) - y ⬝ᵥ ax = 0 := sub_eq_zero.mpr hyax_eq
      simpa [dotProduct, Finset.sum_sub_distrib, mul_sub] using this
    ext i
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      mul_nonneg (hy_pos j).le (sub_nonneg.mpr (hax_le j))).mp hdiff i (Finset.mem_univ i)
    have hsub0 : (A *ᵥ ax) i - ax i = 0 := (mul_eq_zero.mp hterm).resolve_left (hy_pos i).ne'
    simpa using sub_eq_zero.mp hsub0
  have hax_pos : ∀ i, 0 < ax i := hBirr.pos_of_mulVec_eq_smul hax_nn hax_ne hAax
  set d : κ → ℝ := fun i ↦ if 0 < x i then 1 else -1
  have hd_pm : ∀ i, d i = 1 ∨ d i = -1 := fun i ↦ by simp only [d]; split_ifs <;> simp
  have hd_abs : ∀ i, |d i| = 1 := fun i ↦ by rcases hd_pm i with h1 | h1 <;> simp [h1]
  have hx_decomp : ∀ i, x i = d i * ax i := fun i ↦ by
    have hne : x i ≠ 0 := abs_pos.mp (hax_pos i)
    simp only [d, ax]
    split_ifs with hpos
    · simp [abs_of_pos hpos]
    · simp [abs_of_neg (lt_of_le_of_ne (not_lt.mp hpos) hne)]
  have hdx_eq : ∀ i, d i * x i = ax i := fun i ↦ by
    rw [hx_decomp i, ← mul_assoc]
    rcases hd_pm i with h1 | h1 <;> simp [h1]
  refine ⟨d, hd_pm, ?_⟩
  ext i j
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.neg_apply]
  have hsum0 : ∑ k : κ, (|B i k| + d i * B i k * d k) * ax k = 0 := by
    have hArow : ∑ k : κ, |B i k| * ax k = ax i := by
      simpa [Matrix.mulVec, dotProduct, A] using congrFun hAax i
    have hBrow : ∑ k : κ, B i k * x k = -x i := by
      simpa [Matrix.mulVec, dotProduct] using congrFun hBx i
    calc
      ∑ k : κ, (|B i k| + d i * B i k * d k) * ax k
        = (∑ k : κ, |B i k| * ax k) + d i * ∑ k : κ, B i k * (d k * ax k) := by
            simp only [add_mul, Finset.sum_add_distrib, Finset.mul_sum]
            congr 1
            exact Finset.sum_congr rfl fun k _ ↦ by ring
      _ = ax i + d i * (-x i) := by simp_rw [← hx_decomp]; rw [hArow, hBrow]
      _ = 0 := by have := hdx_eq i; linarith
  have hterm_nn : ∀ k : κ, 0 ≤ (|B i k| + d i * B i k * d k) * ax k := fun k ↦ by
    refine mul_nonneg ?_ (hax_pos k).le
    have habs : |d i * B i k * d k| = |B i k| := by
      rw [abs_mul, abs_mul, hd_abs i, hd_abs k, one_mul, mul_one]
    have hle := neg_abs_le (d i * B i k * d k)
    rw [habs] at hle
    linarith
  have hj0 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hterm_nn k).mp hsum0 j
    (Finset.mem_univ j)
  have hsum_ij : |B i j| + d i * B i j * d j = 0 :=
    (mul_eq_zero.mp hj0).resolve_right (hax_pos j).ne'
  change d i * B i j * d j = -|B i j|
  linarith

/-- If `M` is a symmetric hollow real matrix whose negative eigenvalues all equal `-1` and there
exists a nonnegative vector `q` satisfying `|M| *ᵥ q ≤ q` that is strictly positive on every
nonzero row of `M`, then some diagonal `±1` matrix `D` satisfies `D * M * D = -|M|`. -/
theorem exists_sign_diagonal_conj_eq_neg_absMatrix
    {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ}
    (hMsym : M.IsSymm) (hMhol : ∀ i, M i i = 0)
    (hneg : ∀ μ : ℝ, μ < 0 →
      Module.End.HasEigenvalue (Matrix.toEuclideanLin M) μ → μ = -1)
    {q : ι → ℝ} (hq_nn : ∀ i, 0 ≤ q i) (hq_le : absMatrix M *ᵥ q ≤ q)
    (hq_pos : ∀ i, (∃ j, M i j ≠ 0) → 0 < q i) :
    ∃ d : ι → ℝ, (∀ i, d i = 1 ∨ d i = -1) ∧
      Matrix.diagonal d * M * Matrix.diagonal d = -absMatrix M := by
  have hblock : ∀ c : Quotient (supportSetoid hMsym),
      ∃ dc : {x : ι // Quotient.mk (supportSetoid hMsym) x = c} → ℝ,
        (∀ x, dc x = 1 ∨ dc x = -1) ∧
        Matrix.diagonal dc *
          M.submatrix (Subtype.val : {x : ι // Quotient.mk (supportSetoid hMsym) x = c} → ι)
            (Subtype.val : {x : ι // Quotient.mk (supportSetoid hMsym) x = c} → ι) *
          Matrix.diagonal dc =
          -absMatrix
            (M.submatrix (Subtype.val : {x : ι // Quotient.mk (supportSetoid hMsym) x = c} → ι)
              (Subtype.val : {x : ι // Quotient.mk (supportSetoid hMsym) x = c} → ι)) := by
    intro c
    by_cases hc : IsNonIsolatedSupportClass hMsym c
    · have hnt : Nontrivial {x : ι // Quotient.mk (supportSetoid hMsym) x = c} :=
        nontrivial_of_isNonIsolatedSupportClass hMsym hMhol hc
      have hirr := isIrreducible_absMatrix_submatrix_of_isNonIsolatedSupportClass hMsym hc
      set Mc := M.submatrix
        (Subtype.val : {x : ι // Quotient.mk (supportSetoid hMsym) x = c} → ι)
        (Subtype.val : {x : ι // Quotient.mk (supportSetoid hMsym) x = c} → ι)
      set qc : {x : ι // Quotient.mk (supportSetoid hMsym) x = c} → ℝ := fun x ↦ q x.1
      have hqc_pos : ∀ x, 0 < qc x := fun x ↦ by
        obtain ⟨y, hy⟩ := hirr.exists_pos x
        exact hq_pos x.1 ⟨y.1, abs_pos.mp hy⟩
      have hqc_le : absMatrix Mc *ᵥ qc ≤ qc := fun x ↦ by
        refine le_trans ?_ (hq_le x.1)
        simp only [Matrix.mulVec, dotProduct, absMatrix_apply, Mc, Matrix.submatrix_apply, qc]
        let emb : {x : ι // Quotient.mk (supportSetoid hMsym) x = c} ↪ ι :=
          ⟨Subtype.val, Subtype.val_injective⟩
        have hmap : ∑ y : {x : ι // Quotient.mk (supportSetoid hMsym) x = c},
            |M x.1 y.1| * q y.1 =
            ∑ j ∈ (Finset.univ :
              Finset {x : ι // Quotient.mk (supportSetoid hMsym) x = c}).map emb,
              |M x.1 j| * q j := by
          rw [Finset.sum_map]
          rfl
        rw [hmap]
        exact Finset.sum_le_univ_sum_of_nonneg fun j ↦ mul_nonneg (abs_nonneg _) (hq_nn j)
      exact exists_sign_diagonal_conj_eq_neg_absMatrix_of_isIrreducible
        (hMsym.submatrix (Subtype.val : {x : ι // Quotient.mk (supportSetoid hMsym) x = c} → ι))
        (fun x ↦ hMhol x.1) hirr
        (fun μ hμ_lt hμ_eig ↦
          hneg μ hμ_lt (hasEigenvalue_of_supportClass_submatrix hMsym c hμ_eig))
        hqc_pos hqc_le
    · refine ⟨fun _ ↦ 1, fun _ ↦ Or.inl rfl, ?_⟩
      have h0 := submatrix_supportClass_eq_zero_of_not_isNonIsolatedSupportClass hMsym hc
      simp [h0]
  choose dc hdc_pm hdc_eq using hblock
  let d : ι → ℝ := fun i ↦ dc (Quotient.mk (supportSetoid hMsym) i) ⟨i, rfl⟩
  have hd_eq : ∀ (c : Quotient (supportSetoid hMsym)) (i : ι)
      (hi : Quotient.mk (supportSetoid hMsym) i = c), d i = dc c ⟨i, hi⟩ := by
    intro c i hi
    subst hi
    rfl
  refine ⟨d, fun i ↦ hdc_pm _ ⟨i, rfl⟩, ?_⟩
  ext i j
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.neg_apply, absMatrix_apply]
  by_cases hrel : Quotient.mk (supportSetoid hMsym) i = Quotient.mk (supportSetoid hMsym) j
  · set c := Quotient.mk (supportSetoid hMsym) i
    have hi : Quotient.mk (supportSetoid hMsym) i = c := rfl
    have hj : Quotient.mk (supportSetoid hMsym) j = c := hrel.symm
    rw [hd_eq c i hi, hd_eq c j hj]
    have hentry := congrArg (fun A ↦ A ⟨i, hi⟩ ⟨j, hj⟩) (hdc_eq c)
    simpa [Matrix.mul_diagonal, Matrix.diagonal_mul] using hentry
  · simp [apply_eq_zero_of_quotient_ne hMsym hrel]

end Switching

end Papers.arxiv_2609_31389
