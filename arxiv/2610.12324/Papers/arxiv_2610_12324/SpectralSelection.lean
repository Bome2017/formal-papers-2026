module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Augusto Paredes Salazar, James
   Usevitch, Ankit Goel, "Convex Safety Filtering via Spectral Selection for Nonconvex Safe
   Sets", arXiv:2610.12324 (v1), https://arxiv.org/abs/2610.12324. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_12324.Preliminaries

/-!
# Disjunctive Safe Sets and Convex Safety Filters via Spectral Selection

Formalizes Section IV.A–B of Paredes Salazar, Usevitch, and Goel (`arXiv:2610.12324v1`) under
standard Lean axioms:

1. **Disjunctive safe sets**: `disjunctiveSafeSet` (Eq. (17)), characterized by the `j`-th
   ascending eigenvalue `\lambda_j(H(x)) ≥ 0` (equivalently, all ascending eigenvalues from index
   `j` upward are nonnegative), and its decomposition as an indexed union of convex
   orthonormal-compression superlevel sets `{x | 0 ≤ Yᵀ H(x) Y}` when `H` is matrix concave
   (`disjunctiveSafeSet_eq_iUnion`, `convex_orthonormalCompression_superlevel`,
   Proposition 4.1, Eq. (18)).
2. **Eigenvector selection and spectral safe subset function**: `topEigenvectors` selecting an
   orthonormal frame of eigenvectors associated with `\lambda_j(A), ..., \lambda_p(A)`
   (`isOrthonormalCols_topEigenvectors`, `topEigenvectors_transpose_mul_mul_eq_diagonal`),
   state-dependent spectral compression `selectedEigenvectors` (`Y(x)`), `selectedEigenvalueDiag`
   (`\Lambda(x)`, Eq. (19)), `spectralSafeSubsetFn` (`\Phi_H(z, x)`, Eq. (20)), and verification
   that `\Phi_H` is a safe subset function for `\mathcal{S}^{(j)}` on `\mathbb{R}^n`
   (`spectralSafeSubsetFn_isSafeSubsetFunction`, Lemma 4.1).
3. **Convex spectral safety filter and main theorem**: `spectralFilterAdmissibleSet` (Eq. (21)),
   convexity of the admissible input set and Euclidean-norm safety filter program
   (`convex_spectralFilterAdmissibleSet`, `convexOn_spectralFilterObjective`, Theorem 2,
   Eq. (22)), SDTE-MCBF validity and forward invariance of `\mathcal{S}^{(j)}`
   (`spectralSafeSubsetFn_isSDTEMCBF`, `spectralFilter_forward_invariant`,
   `spectralFilter_isForwardInvariant`), and geometric lower bounds
   `\lambda_i(H(x_k)) ≥ (1 - \gamma)^k \lambda_i(H(x_0))` for all `i ≥ j` along arbitrary
   closed-loop trajectories (`spectralFilter_eigenvalue_step_bound`,
   `spectralFilter_eigenvalue_geometric_bound`, Eq. (23)).

## Main declarations

- `disjunctiveSafeSet`, `disjunctiveSafeSet_eq_iUnion_of_isSymm`, `disjunctiveSafeSet_eq_iUnion`,
  `convex_orthonormalCompression_superlevel`.
- `topEigenvectors`, `isOrthonormalCols_topEigenvectors`,
  `topEigenvectors_transpose_mul_mul_eq_diagonal`, `selectedEigenvectors`,
  `selectedEigenvalueDiag`, `spectralSafeSubsetFn`, `spectralSafeSubsetFn_isSafeSubsetFunction`.
- `spectralFilterAdmissibleSet`, `convex_spectralFilterAdmissibleSet`,
  `convexOn_spectralFilterObjective`, `spectralSafeSubsetFn_isSDTEMCBF`,
  `spectralFilter_forward_invariant`, `spectralFilter_isForwardInvariant`,
  `spectralFilter_eigenvalue_step_bound`, `spectralFilter_eigenvalue_geometric_bound`,
  `spectralFilter_main`.

## Source correspondence

- `main.tex`:
  - Eq. (17): `disjunctiveSafeSet`, `mem_disjunctiveSafeSet_iff_forall_ge`,
    `disjunctiveSafeSet_zero_eq_posSemidef`
  - Proposition 4.1, Eq. (18): `disjunctiveSafeSet_eq_iUnion_of_isSymm`,
    `disjunctiveSafeSet_eq_iUnion`, `convex_orthonormalCompression_superlevel`
  - Eq. (19): `topEigenvectors`, `isOrthonormalCols_topEigenvectors`,
    `topEigenvectors_transpose_mul_mul_eq_diagonal`, `selectedEigenvectors`,
    `selectedEigenvalueDiag`, `selectedEigenvalueDiag_eq_diagonal`
  - Eq. (20): `spectralSafeSubsetFn`
  - Lemma 4.1: `spectralSafeSubsetFn_isSafeSubsetFunction`
  - Eq. (21): `spectralFilterAdmissibleSet`, `mem_spectralFilterAdmissibleSet_iff`
  - Theorem 2, Eqs. (22)–(23): `convex_spectralFilterAdmissibleSet`,
    `convexOn_spectralFilterObjective`, `spectralSafeSubsetFn_isSDTEMCBF`,
    `spectralFilter_forward_invariant`, `spectralFilter_isForwardInvariant`,
    `spectralFilter_eigenvalue_step_bound`, `spectralFilter_eigenvalue_geometric_bound`,
    `spectralFilter_main`
-/

@[expose] public section

open Matrix
open scoped MatrixOrder

namespace Papers.arxiv_2610_12324

/-! ### 1. Disjunctive Safe Sets and Eigenvector Selection -/

section DisjunctiveAndSelection

variable {n p : Type*} [Fintype p] [DecidableEq p]

/-- **Disjunctive safe set** `\mathcal{S}^{(j)} = {x | 0 ≤ \lambda_j(H(x))}` (Eq. (17)),
where `\lambda_j` denotes the `j`-th ascending eigenvalue of the real symmetric matrix `H x`. -/
def disjunctiveSafeSet (H : (n → ℝ) → Matrix p p ℝ) (hH : ∀ x, (H x).IsSymm)
    (j : Fin (Fintype.card p)) : Set (n → ℝ) :=
  {x | 0 ≤ (isHermitian_iff_isSymm.mpr (hH x)).eigenvaluesInc j}

/-- Definitional characterization of `disjunctiveSafeSet`. -/
theorem disjunctiveSafeSet_def (H : (n → ℝ) → Matrix p p ℝ) (hH : ∀ x, (H x).IsSymm)
    (j : Fin (Fintype.card p)) :
    disjunctiveSafeSet H hH j =
      {x | 0 ≤ (isHermitian_iff_isSymm.mpr (hH x)).eigenvaluesInc j} := rfl

@[simp, grind =]
theorem mem_disjunctiveSafeSet_iff {H : (n → ℝ) → Matrix p p ℝ} {hH : ∀ x, (H x).IsSymm}
    {j : Fin (Fintype.card p)} {x : n → ℝ} :
    x ∈ disjunctiveSafeSet H hH j ↔
      0 ≤ (isHermitian_iff_isSymm.mpr (hH x)).eigenvaluesInc j := Iff.rfl

/-- Since ascending eigenvalues are nondecreasing, `x ∈ \mathcal{S}^{(j)}` holds if and only if
every ascending eigenvalue from index `j` upward is nonnegative (Eq. (17)). -/
theorem mem_disjunctiveSafeSet_iff_forall_ge {H : (n → ℝ) → Matrix p p ℝ}
    {hH : ∀ x, (H x).IsSymm} {j : Fin (Fintype.card p)} {x : n → ℝ} :
    x ∈ disjunctiveSafeSet H hH j ↔
      ∀ i : Fin (Fintype.card p), j ≤ i →
        0 ≤ (isHermitian_iff_isSymm.mpr (hH x)).eigenvaluesInc i := by
  refine ⟨fun hx i hji ↦ hx.trans ((isHermitian_iff_isSymm.mpr (hH x)).eigenvaluesInc_mono hji),
    fun h ↦ h j le_rfl⟩

/-- At the lowest index `j = 0` (`1` in 1-based indexing), `\mathcal{S}^{(0)}` coincides with the
conjunctive positive-semidefinite safe set `{x | 0 ≤ H x}` (Eq. (17)). -/
theorem disjunctiveSafeSet_zero_eq_posSemidef (H : (n → ℝ) → Matrix p p ℝ)
    (hH : ∀ x, (H x).IsSymm) (hp : 0 < Fintype.card p) :
    disjunctiveSafeSet H hH ⟨0, hp⟩ = {x | 0 ≤ H x} := by
  ext x
  rw [mem_disjunctiveSafeSet_iff, Set.mem_ofPred_eq, Matrix.le_iff, sub_zero]
  let hHx := isHermitian_iff_isSymm.mpr (hH x)
  refine ⟨fun h0 ↦ (IsHermitian.posSemidef_iff_eigenvalues_nonneg hHx).mpr fun r ↦ ?_,
    fun hpsd ↦ hpsd.eigenvaluesInc_nonneg ⟨0, hp⟩⟩
  let e : Fin (Fintype.card p) ≃ p := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card p))
  have heig : hHx.eigenvalues r = hHx.eigenvaluesInc (e.symm r).rev := by
    simp only [e, IsHermitian.eigenvalues, IsHermitian.eigenvaluesInc_def, Fin.rev_rev]
  rw [heig]
  exact h0.trans (hHx.eigenvaluesInc_mono (Nat.zero_le _))

/-- Orthonormal `p × (card p - j)` matrix whose `k`-th column is the `(j + k)`-th ascending
eigenvector of a real symmetric matrix `A` from `IsHermitian.eigenvectorBasis` (Eq. (19)). -/
noncomputable def topEigenvectors {A : Matrix p p ℝ} (hA : A.IsSymm)
    (j : Fin (Fintype.card p)) : Matrix p (Fin (Fintype.card p - j.1)) ℝ :=
  fun i k ↦
    let idx : p := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card p))
      (⟨j.1 + k.1, by omega⟩ : Fin (Fintype.card p)).rev
    ⇑((isHermitian_iff_isSymm.mpr hA).eigenvectorBasis idx) i

/-- Definitional characterization of `topEigenvectors`. -/
theorem topEigenvectors_def {A : Matrix p p ℝ} (hA : A.IsSymm)
    (j : Fin (Fintype.card p)) (i : p) (k : Fin (Fintype.card p - j.1)) :
    topEigenvectors hA j i k =
      ⇑((isHermitian_iff_isSymm.mpr hA).eigenvectorBasis
        (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card p))
          (⟨j.1 + k.1, by omega⟩ : Fin (Fintype.card p)).rev)) i := rfl

omit [DecidableEq p] in
private noncomputable def topEigenvectorIndex (j : Fin (Fintype.card p))
    (k : Fin (Fintype.card p - j.1)) : p :=
  Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card p))
    (⟨j.1 + k.1, by omega⟩ : Fin (Fintype.card p)).rev

omit [DecidableEq p] in
private lemma topEigenvectorIndex_injective (j : Fin (Fintype.card p)) :
    Function.Injective (topEigenvectorIndex (p := p) j) := by
  intro k₁ k₂ h
  have hrev := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card p))).injective h
  have hfin := Fin.rev_injective hrev
  have hval := congrArg Fin.val hfin
  exact Fin.ext (by dsimp at hval; omega)

private lemma topEigenvectors_eq_submatrix_eigenvectorUnitary {A : Matrix p p ℝ} (hA : A.IsSymm)
    (j : Fin (Fintype.card p)) :
    topEigenvectors hA j =
      ((isHermitian_iff_isSymm.mpr hA).eigenvectorUnitary : Matrix p p ℝ).submatrix id
        (topEigenvectorIndex j) := rfl

/-- The selected eigenvector matrix `topEigenvectors hA j` has orthonormal columns:
`(topEigenvectors hA j)ᵀ * topEigenvectors hA j = 1` (Eq. (19)). -/
theorem isOrthonormalCols_topEigenvectors {A : Matrix p p ℝ} (hA : A.IsSymm)
    (j : Fin (Fintype.card p)) :
    (topEigenvectors hA j).IsOrthonormalCols := by
  rw [isOrthonormalCols_iff, topEigenvectors_eq_submatrix_eigenvectorUnitary]
  let hAh := isHermitian_iff_isSymm.mpr hA
  let U : Matrix p p ℝ := hAh.eigenvectorUnitary
  have hUtU : Uᵀ * U = 1 := by
    simpa only [U, Unitary.coe_star, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial] using Unitary.coe_star_mul_self hAh.eigenvectorUnitary
  change (U.submatrix id (topEigenvectorIndex j))ᵀ * U.submatrix id (topEigenvectorIndex j) = 1
  rw [transpose_submatrix]
  have hmul :
      Uᵀ.submatrix (topEigenvectorIndex j) id * U.submatrix id (topEigenvectorIndex j) =
        (Uᵀ * U).submatrix (topEigenvectorIndex j) (topEigenvectorIndex j) := by
    simpa using
      submatrix_mul_equiv Uᵀ U (topEigenvectorIndex j) (Equiv.refl p) (topEigenvectorIndex j)
  rw [hmul, hUtU]
  exact submatrix_one (topEigenvectorIndex j) (topEigenvectorIndex_injective j)

/-- Compressing `A` by `topEigenvectors hA j` yields the diagonal matrix of top ascending
eigenvalues `\mathrm{diag}(\lambda_j(A), ..., \lambda_p(A))` (Eq. (19)). -/
theorem topEigenvectors_transpose_mul_mul_eq_diagonal {A : Matrix p p ℝ} (hA : A.IsSymm)
    (j : Fin (Fintype.card p)) :
    (topEigenvectors hA j)ᵀ * A * topEigenvectors hA j =
      Matrix.diagonal fun k : Fin (Fintype.card p - j.1) ↦
        (isHermitian_iff_isSymm.mpr hA).eigenvaluesInc ⟨j.1 + k.1, by omega⟩ := by
  let hAh := isHermitian_iff_isSymm.mpr hA
  let U : Matrix p p ℝ := hAh.eigenvectorUnitary
  have hdiagU : Uᵀ * A * U = Matrix.diagonal hAh.eigenvalues := by
    have hspec := hAh.conjStarAlgAut_star_eigenvectorUnitary
    simpa only [Unitary.conjStarAlgAut_star_apply, U, Unitary.coe_star, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, Function.id_comp,
      Matrix.mul_assoc] using hspec
  rw [topEigenvectors_eq_submatrix_eigenvectorUnitary]
  change (U.submatrix id (topEigenvectorIndex j))ᵀ * A * U.submatrix id (topEigenvectorIndex j) = _
  have hsub :
      (U.submatrix id (topEigenvectorIndex j))ᵀ * A * U.submatrix id (topEigenvectorIndex j) =
        (Uᵀ * A * U).submatrix (topEigenvectorIndex j) (topEigenvectorIndex j) := by
    rw [transpose_submatrix]
    have h1 : Uᵀ.submatrix (topEigenvectorIndex j) id * A =
        (Uᵀ * A).submatrix (topEigenvectorIndex j) id := by
      simpa using submatrix_mul_equiv Uᵀ A (topEigenvectorIndex j) (Equiv.refl p) id
    rw [h1]
    simpa using
      submatrix_mul_equiv (Uᵀ * A) U (topEigenvectorIndex j) (Equiv.refl p)
        (topEigenvectorIndex j)
  rw [hsub, hdiagU, submatrix_diagonal _ _ (topEigenvectorIndex_injective j)]
  congr 1
  ext k
  simp only [Function.comp_apply, topEigenvectorIndex, IsHermitian.eigenvalues,
    Equiv.symm_apply_apply, IsHermitian.eigenvaluesInc_def]

/-- State-dependent selected eigenvector matrix `Y(x) ∈ \mathcal{O}_{p, r}` associated with
`\lambda_j(H(x)), ..., \lambda_p(H(x))` (Eq. (19)). -/
noncomputable def selectedEigenvectors (H : (n → ℝ) → Matrix p p ℝ) (hH : ∀ x, (H x).IsSymm)
    (j : Fin (Fintype.card p)) (x : n → ℝ) : Matrix p (Fin (Fintype.card p - j.1)) ℝ :=
  topEigenvectors (hH x) j

/-- Definitional characterization of `selectedEigenvectors`. -/
theorem selectedEigenvectors_def (H : (n → ℝ) → Matrix p p ℝ) (hH : ∀ x, (H x).IsSymm)
    (j : Fin (Fintype.card p)) (x : n → ℝ) :
    selectedEigenvectors H hH j x = topEigenvectors (hH x) j := rfl

/-- At every state `x`, `selectedEigenvectors H hH j x` has orthonormal columns. -/
theorem isOrthonormalCols_selectedEigenvectors (H : (n → ℝ) → Matrix p p ℝ)
    (hH : ∀ x, (H x).IsSymm) (j : Fin (Fintype.card p)) (x : n → ℝ) :
    (selectedEigenvectors H hH j x).IsOrthonormalCols :=
  isOrthonormalCols_topEigenvectors (hH x) j

/-- Diagonal compression `\Lambda(x) = Y(x)ᵀ H(x) Y(x)` at the current state `x` (Eq. (19)). -/
noncomputable def selectedEigenvalueDiag (H : (n → ℝ) → Matrix p p ℝ) (hH : ∀ x, (H x).IsSymm)
    (j : Fin (Fintype.card p)) (x : n → ℝ) :
    Matrix (Fin (Fintype.card p - j.1)) (Fin (Fintype.card p - j.1)) ℝ :=
  (selectedEigenvectors H hH j x)ᵀ * H x * selectedEigenvectors H hH j x

/-- Definitional characterization of `selectedEigenvalueDiag`. -/
theorem selectedEigenvalueDiag_def (H : (n → ℝ) → Matrix p p ℝ) (hH : ∀ x, (H x).IsSymm)
    (j : Fin (Fintype.card p)) (x : n → ℝ) :
    selectedEigenvalueDiag H hH j x =
      (selectedEigenvectors H hH j x)ᵀ * H x * selectedEigenvectors H hH j x := rfl

/-- `\Lambda(x)` equals `\mathrm{diag}(\lambda_j(H(x)), ..., \lambda_p(H(x)))` (Eq. (19)). -/
theorem selectedEigenvalueDiag_eq_diagonal (H : (n → ℝ) → Matrix p p ℝ) (hH : ∀ x, (H x).IsSymm)
    (j : Fin (Fintype.card p)) (x : n → ℝ) :
    selectedEigenvalueDiag H hH j x =
      Matrix.diagonal fun k : Fin (Fintype.card p - j.1) ↦
        (isHermitian_iff_isSymm.mpr (hH x)).eigenvaluesInc ⟨j.1 + k.1, by omega⟩ :=
  topEigenvectors_transpose_mul_mul_eq_diagonal (hH x) j

/-- `\Lambda(x)` is symmetric at every state `x`. -/
theorem isSymm_selectedEigenvalueDiag (H : (n → ℝ) → Matrix p p ℝ) (hH : ∀ x, (H x).IsSymm)
    (j : Fin (Fintype.card p)) (x : n → ℝ) :
    (selectedEigenvalueDiag H hH j x).IsSymm := by
  rw [selectedEigenvalueDiag_eq_diagonal]
  exact isSymm_diagonal _

/-- Spectral safe subset function `\Phi_H(z, x) = Y(x)ᵀ H(z) Y(x)` (Eq. (20)). -/
noncomputable def spectralSafeSubsetFn (H : (n → ℝ) → Matrix p p ℝ) (hH : ∀ x, (H x).IsSymm)
    (j : Fin (Fintype.card p)) (z x : n → ℝ) :
    Matrix (Fin (Fintype.card p - j.1)) (Fin (Fintype.card p - j.1)) ℝ :=
  (selectedEigenvectors H hH j x)ᵀ * H z * selectedEigenvectors H hH j x

/-- Definitional characterization of `spectralSafeSubsetFn`. -/
theorem spectralSafeSubsetFn_def (H : (n → ℝ) → Matrix p p ℝ) (hH : ∀ x, (H x).IsSymm)
    (j : Fin (Fintype.card p)) (z x : n → ℝ) :
    spectralSafeSubsetFn H hH j z x =
      (selectedEigenvectors H hH j x)ᵀ * H z * selectedEigenvectors H hH j x := rfl

/-- Evaluating `\Phi_H` on the diagonal `(x, x)` recovers `\Lambda(x)` (Eq. (20)). -/
theorem spectralSafeSubsetFn_self (H : (n → ℝ) → Matrix p p ℝ) (hH : ∀ x, (H x).IsSymm)
    (j : Fin (Fintype.card p)) (x : n → ℝ) :
    spectralSafeSubsetFn H hH j x x = selectedEigenvalueDiag H hH j x := rfl

/-- `\Phi_H(z, x)` is symmetric for all `z, x`. -/
theorem isSymm_spectralSafeSubsetFn (H : (n → ℝ) → Matrix p p ℝ) (hH : ∀ x, (H x).IsSymm)
    (j : Fin (Fintype.card p)) (z x : n → ℝ) :
    (spectralSafeSubsetFn H hH j z x).IsSymm := by
  change ((selectedEigenvectors H hH j x)ᵀ * H z * selectedEigenvectors H hH j x)ᵀ =
    (selectedEigenvectors H hH j x)ᵀ * H z * selectedEigenvectors H hH j x
  rw [Matrix.transpose_mul, Matrix.transpose_mul, transpose_transpose, (hH z).eq,
    ← Matrix.mul_assoc]

/-! ### 2. Union-of-Convex-Sets Representation and Safe Subset Property -/

private lemma mem_disjunctiveSafeSet_of_orthonormal_compression_nonneg
    {H : (n → ℝ) → Matrix p p ℝ} (hH : ∀ x, (H x).IsSymm) (j : Fin (Fintype.card p))
    {Y : Matrix p (Fin (Fintype.card p - j.1)) ℝ} (hY : Y.IsOrthonormalCols)
    {z : n → ℝ} (hz : 0 ≤ Yᵀ * H z * Y) :
    z ∈ disjunctiveSafeSet H hH j := by
  have hpsd : (Yᵀ * H z * Y).PosSemidef := by
    simpa only [sub_zero] using Matrix.le_iff.mp hz
  obtain ⟨_, hinterl⟩ := cauchy_interlacing_orthonormal (hH z) hY
  have hr_pos : 0 < Fintype.card (Fin (Fintype.card p - j.1)) := by
    rw [Fintype.card_fin]
    omega
  let i₀ : Fin (Fintype.card (Fin (Fintype.card p - j.1))) := ⟨0, hr_pos⟩
  have hup := (hinterl i₀).2
  have hconj : Yᴴ * H z * Y = Yᵀ * H z * Y := by
    rw [conjTranspose_eq_transpose_of_trivial]
  rw [IsHermitian.eigenvaluesInc_congr hconj
    (isHermitian_conjTranspose_mul_mul Y (isHermitian_iff_isSymm.mpr (hH z))) hpsd.isHermitian]
    at hup
  have h0 : 0 ≤ hpsd.isHermitian.eigenvaluesInc i₀ := hpsd.eigenvaluesInc_nonneg i₀
  have hidx :
      (⟨i₀.1 + (Fintype.card p - Fintype.card (Fin (Fintype.card p - j.1))),
        by have := i₀.2; omega⟩ : Fin (Fintype.card p)) = j := by
    ext
    simp only [i₀, Fintype.card_fin]
    omega
  rw [hidx] at hup
  exact h0.trans hup

/-- `0 ≤ \Lambda(x)` holds if and only if `x ∈ \mathcal{S}^{(j)}` (Eq. (19)). -/
theorem nonneg_selectedEigenvalueDiag_iff {H : (n → ℝ) → Matrix p p ℝ} (hH : ∀ x, (H x).IsSymm)
    (j : Fin (Fintype.card p)) (x : n → ℝ) :
    0 ≤ selectedEigenvalueDiag H hH j x ↔ x ∈ disjunctiveSafeSet H hH j := by
  refine ⟨fun h ↦ mem_disjunctiveSafeSet_of_orthonormal_compression_nonneg hH j
      (isOrthonormalCols_selectedEigenvectors H hH j x) h,
    fun hx ↦ ?_⟩
  rw [Matrix.le_iff, sub_zero, selectedEigenvalueDiag_eq_diagonal, posSemidef_diagonal_iff]
  intro k
  have hjk : j ≤ (⟨j.1 + k.1, by omega⟩ : Fin (Fintype.card p)) := Nat.le_add_right j.1 k.1
  exact hx.trans ((isHermitian_iff_isSymm.mpr (hH x)).eigenvaluesInc_mono hjk)

/-- Orthonormal-compression union representation of `\mathcal{S}^{(j)}` for any pointwisely
symmetric matrix mapping `H` (Proposition 4.1, Eq. (18)). -/
theorem disjunctiveSafeSet_eq_iUnion_of_isSymm (H : (n → ℝ) → Matrix p p ℝ)
    (hH : ∀ x, (H x).IsSymm) (j : Fin (Fintype.card p)) :
    disjunctiveSafeSet H hH j =
      ⋃ (Y : Matrix p (Fin (Fintype.card p - j.1)) ℝ) (_ : Y.IsOrthonormalCols),
        {x | 0 ≤ Yᵀ * H x * Y} := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
  refine ⟨fun hx ↦ ⟨selectedEigenvectors H hH j x,
      isOrthonormalCols_selectedEigenvectors H hH j x,
      (nonneg_selectedEigenvalueDiag_iff hH j x).mpr hx⟩,
    fun ⟨Y, hY, hxY⟩ ↦ mem_disjunctiveSafeSet_of_orthonormal_compression_nonneg hH j hY hxY⟩

/-- **Union-of-convex-sets representation of `\mathcal{S}^{(j)}`** (Proposition 4.1, Eq. (18)):
for matrix concave `H`, `\mathcal{S}^{(j)}` equals the union over all orthonormal matrices
`Y ∈ \mathcal{O}_{p, r}` of `{x | 0 ≤ Yᵀ H(x) Y}`. -/
theorem disjunctiveSafeSet_eq_iUnion {H : (n → ℝ) → Matrix p p ℝ}
    (hH : IsMatrixConcave H) (j : Fin (Fintype.card p)) :
    disjunctiveSafeSet H (fun x ↦ hH.isSymm x) j =
      ⋃ (Y : Matrix p (Fin (Fintype.card p - j.1)) ℝ) (_ : Y.IsOrthonormalCols),
        {x | 0 ≤ Yᵀ * H x * Y} :=
  disjunctiveSafeSet_eq_iUnion_of_isSymm H (fun x ↦ hH.isSymm x) j

omit [DecidableEq p] in
/-- **Convexity of each compression superlevel piece** (Proposition 4.1): when `H` is matrix
concave, `{x | 0 ≤ Yᵀ H(x) Y}` is convex for every
`Y : Matrix p (Fin (Fintype.card p - j.1)) ℝ`. -/
theorem convex_orthonormalCompression_superlevel {H : (n → ℝ) → Matrix p p ℝ}
    (hH : IsMatrixConcave H) (j : Fin (Fintype.card p))
    (Y : Matrix p (Fin (Fintype.card p - j.1)) ℝ) :
    Convex ℝ {x : n → ℝ | 0 ≤ Yᵀ * H x * Y} :=
  (hH.transpose_mul_mul Y).convex_superlevel 0

/-- **`\Phi_H` is a safe subset function for `\mathcal{S}^{(j)}` on `\mathbb{R}^n`** (Lemma 4.1):
`\Phi_H(z, x)` is symmetric, `0 ≤ \Phi_H(z, x)` implies `z ∈ \mathcal{S}^{(j)}` for all
`x, z ∈ \mathbb{R}^n`, and `0 ≤ \Phi_H(x, x)` for all `x ∈ \mathcal{S}^{(j)}`. -/
theorem spectralSafeSubsetFn_isSafeSubsetFunction (H : (n → ℝ) → Matrix p p ℝ)
    (hH : ∀ x, (H x).IsSymm) (j : Fin (Fintype.card p)) :
    IsSafeSubsetFunction (disjunctiveSafeSet H hH j) Set.univ
      (spectralSafeSubsetFn H hH j) :=
  ⟨Set.subset_univ _, isSymm_spectralSafeSubsetFn H hH j,
    fun x _ _ hz ↦ mem_disjunctiveSafeSet_of_orthonormal_compression_nonneg hH j
      (isOrthonormalCols_selectedEigenvectors H hH j x) hz,
    fun x hx ↦ (nonneg_selectedEigenvalueDiag_iff hH j x).mpr hx⟩

end DisjunctiveAndSelection

/-! ### 3. Convex Spectral Safety Filter and Main Theorem -/

section SpectralSafetyFilter

variable {n m p : Type*} [Fintype m] [Fintype p] [DecidableEq p]

/-- Admissible control input set `\mathcal{K}_{\Phi_H}(x)` defined by the spectral compression
constraint `(1 - γ) \Lambda(x) ≤ Y(x)ᵀ H(f(x) + g(x) u) Y(x)` (Eq. (21)). -/
noncomputable def spectralFilterAdmissibleSet (f : (n → ℝ) → (n → ℝ)) (g : (n → ℝ) → Matrix n m ℝ)
    (H : (n → ℝ) → Matrix p p ℝ) (hH : ∀ x, (H x).IsSymm) (j : Fin (Fintype.card p))
    (γ : ℝ) (x : n → ℝ) : Set (m → ℝ) :=
  sdteAdmissibleSet f g (spectralSafeSubsetFn H hH j) γ x

/-- Definitional characterization of `spectralFilterAdmissibleSet`. -/
theorem spectralFilterAdmissibleSet_def (f : (n → ℝ) → (n → ℝ)) (g : (n → ℝ) → Matrix n m ℝ)
    (H : (n → ℝ) → Matrix p p ℝ) (hH : ∀ x, (H x).IsSymm) (j : Fin (Fintype.card p))
    (γ : ℝ) (x : n → ℝ) :
    spectralFilterAdmissibleSet f g H hH j γ x =
      sdteAdmissibleSet f g (spectralSafeSubsetFn H hH j) γ x := rfl

@[simp, grind =]
theorem mem_spectralFilterAdmissibleSet_iff {f : (n → ℝ) → (n → ℝ)}
    {g : (n → ℝ) → Matrix n m ℝ} {H : (n → ℝ) → Matrix p p ℝ} {hH : ∀ x, (H x).IsSymm}
    {j : Fin (Fintype.card p)} {γ : ℝ} {x : n → ℝ} {u : m → ℝ} :
    u ∈ spectralFilterAdmissibleSet f g H hH j γ x ↔
      (1 - γ) • selectedEigenvalueDiag H hH j x ≤
        (selectedEigenvectors H hH j x)ᵀ * H (f x + g x *ᵥ u) *
          selectedEigenvectors H hH j x := by
  simp only [spectralFilterAdmissibleSet, mem_sdteAdmissibleSet_iff, spectralSafeSubsetFn_def,
    selectedEigenvalueDiag_def, controlAffineStep_def]

/-- Matrix concavity of `u ↦ \Phi_H(f(x) + g(x) u, x)` in the control input `u` when `H` is matrix
concave (Theorem 2). -/
theorem isMatrixConcave_spectralSafeSubsetFn_step (f : (n → ℝ) → (n → ℝ))
    (g : (n → ℝ) → Matrix n m ℝ) {H : (n → ℝ) → Matrix p p ℝ} (hH : IsMatrixConcave H)
    (j : Fin (Fintype.card p)) (x : n → ℝ) :
    IsMatrixConcave
      (fun u : m → ℝ ↦ spectralSafeSubsetFn H hH.isSymm j (controlAffineStep f g x u) x) := by
  have hcomp :=
    (hH.transpose_mul_mul (selectedEigenvectors H hH.isSymm j x)).comp_affine
      (g x).mulVecLin (f x)
  simpa only [spectralSafeSubsetFn_def, controlAffineStep_def, mulVecLin_apply, add_comm (f x)]
    using hcomp

/-- **Convexity of the spectral safety filter admissible set** (Theorem 2(i), Eq. (22)): when `H`
is matrix concave, `spectralFilterAdmissibleSet f g H hH.isSymm j γ x` is a convex subset of
`m → ℝ` for every state `x : n → ℝ`. -/
theorem convex_spectralFilterAdmissibleSet (f : (n → ℝ) → (n → ℝ))
    (g : (n → ℝ) → Matrix n m ℝ) {H : (n → ℝ) → Matrix p p ℝ} (hH : IsMatrixConcave H)
    (j : Fin (Fintype.card p)) (γ : ℝ) (x : n → ℝ) :
    Convex ℝ (spectralFilterAdmissibleSet f g H hH.isSymm j γ x) :=
  (isMatrixConcave_spectralSafeSubsetFn_step f g hH j x).convex_superlevel
    ((1 - γ) • selectedEigenvalueDiag H hH.isSymm j x)

/-- **Convexity of the Euclidean-norm safety filter program** (Theorem 2(i), Eq. (22)): for any
nominal controller `u_nom : (n → ℝ) → (m → ℝ)` and matrix concave `H`, the objective
`u ↦ ‖u - u_nom(x)‖₂` is convex on the convex feasible set
`spectralFilterAdmissibleSet f g H hH.isSymm j γ x`. -/
theorem convexOn_spectralFilterObjective (f : (n → ℝ) → (n → ℝ))
    (g : (n → ℝ) → Matrix n m ℝ) {H : (n → ℝ) → Matrix p p ℝ} (hH : IsMatrixConcave H)
    (j : Fin (Fintype.card p)) (γ : ℝ) (u_nom : (n → ℝ) → (m → ℝ)) (x : n → ℝ) :
    ConvexOn ℝ (spectralFilterAdmissibleSet f g H hH.isSymm j γ x)
      (fun u : m → ℝ ↦ ‖(WithLp.toLp 2 (u - u_nom x) : EuclideanSpace ℝ m)‖) := by
  refine ⟨convex_spectralFilterAdmissibleSet f g hH j γ x, fun u₁ _ u₂ _ a b ha hb hab ↦ ?_⟩
  dsimp only
  have hdecomp : a • u₁ + b • u₂ - u_nom x = a • (u₁ - u_nom x) + b • (u₂ - u_nom x) := by
    calc a • u₁ + b • u₂ - u_nom x
        = a • u₁ + b • u₂ - (a + b) • u_nom x := by rw [hab, one_smul]
      _ = a • (u₁ - u_nom x) + b • (u₂ - u_nom x) := by
          rw [add_smul, smul_sub, smul_sub]; abel
  rw [hdecomp, WithLp.toLp_add, WithLp.toLp_smul, WithLp.toLp_smul, smul_eq_mul, smul_eq_mul]
  calc ‖a • (WithLp.toLp 2 (u₁ - u_nom x) : EuclideanSpace ℝ m) +
          b • (WithLp.toLp 2 (u₂ - u_nom x) : EuclideanSpace ℝ m)‖
      ≤ ‖a • (WithLp.toLp 2 (u₁ - u_nom x) : EuclideanSpace ℝ m)‖ +
          ‖b • (WithLp.toLp 2 (u₂ - u_nom x) : EuclideanSpace ℝ m)‖ := norm_add_le _ _
    _ = a * ‖(WithLp.toLp 2 (u₁ - u_nom x) : EuclideanSpace ℝ m)‖ +
          b * ‖(WithLp.toLp 2 (u₂ - u_nom x) : EuclideanSpace ℝ m)‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]

/-- Under `0 < γ ≤ 1` and global feasibility of `spectralFilterAdmissibleSet`, `\Phi_H` is an
SDTE-MCBF for `\mathcal{S}^{(j)}` on `\mathbb{R}^n` (Theorem 2, proof of part (ii)). -/
theorem spectralSafeSubsetFn_isSDTEMCBF {f : (n → ℝ) → (n → ℝ)} {g : (n → ℝ) → Matrix n m ℝ}
    {H : (n → ℝ) → Matrix p p ℝ} (hH : ∀ x, (H x).IsSymm) (j : Fin (Fintype.card p))
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hfeas : ∀ x : n → ℝ, (spectralFilterAdmissibleSet f g H hH j γ x).Nonempty) :
    IsSDTEMCBF f g (disjunctiveSafeSet H hH j) Set.univ (spectralSafeSubsetFn H hH j) :=
  ⟨spectralSafeSubsetFn_isSafeSubsetFunction H hH j, γ, hγ0, hγ1, fun x _ ↦ hfeas x⟩

/-- **Forward invariance of `\mathcal{S}^{(j)}` under the spectral safety filter** (Theorem 2(ii)):
for `γ ≤ 1`, any trajectory `(x_k, u_k)` satisfying `x_{k+1} = f(x_k) + g(x_k) u_k` and
`u_k ∈ spectralFilterAdmissibleSet f g H hH j γ (x_k)` with `x_0 ∈ \mathcal{S}^{(j)}` satisfies
`x_k ∈ \mathcal{S}^{(j)}` for all `k : ℕ`. -/
theorem spectralFilter_forward_invariant {f : (n → ℝ) → (n → ℝ)} {g : (n → ℝ) → Matrix n m ℝ}
    {H : (n → ℝ) → Matrix p p ℝ} {hH : ∀ x, (H x).IsSymm}
    {j : Fin (Fintype.card p)} {γ : ℝ} (hγ1 : γ ≤ 1)
    {x : ℕ → (n → ℝ)} {u : ℕ → (m → ℝ)}
    (hstep : ∀ k, x (k + 1) = controlAffineStep f g (x k) (u k))
    (hu : ∀ k, u k ∈ spectralFilterAdmissibleSet f g H hH j γ (x k))
    (hx0 : x 0 ∈ disjunctiveSafeSet H hH j) :
    ∀ k, x k ∈ disjunctiveSafeSet H hH j :=
  sdte_mcbf_forward_invariant (spectralSafeSubsetFn_isSafeSubsetFunction H hH j) hγ1 hstep hu hx0

/-- State-feedback form of forward invariance (Theorem 2(ii)): any feedback control law `κ` taking
values in `spectralFilterAdmissibleSet` renders `\mathcal{S}^{(j)}` forward invariant. -/
theorem spectralFilter_isForwardInvariant {f : (n → ℝ) → (n → ℝ)} {g : (n → ℝ) → Matrix n m ℝ}
    {H : (n → ℝ) → Matrix p p ℝ} {hH : ∀ x, (H x).IsSymm}
    {j : Fin (Fintype.card p)} {γ : ℝ} (hγ1 : γ ≤ 1)
    {κ : (n → ℝ) → (m → ℝ)}
    (hκ : ∀ x, κ x ∈ spectralFilterAdmissibleSet f g H hH j γ x) :
    IsForwardInvariant f g κ (disjunctiveSafeSet H hH j) :=
  fun x₀ hx0 k ↦
    spectralFilter_forward_invariant hγ1 (closedLoopTrajectory_succ f g κ x₀)
      (fun _ ↦ hκ _) hx0 k

/-- **One-step spectral decay inequality** (Theorem 2, step of part (iii)): if `γ ≤ 1` and
`u ∈ spectralFilterAdmissibleSet f g H hH j γ x`, then every ascending eigenvalue with index
`i ≥ j` satisfies `(1 - γ) * \lambda_i(H(x)) ≤ \lambda_i(H(f(x) + g(x) u))`. -/
theorem spectralFilter_eigenvalue_step_bound {f : (n → ℝ) → (n → ℝ)}
    {g : (n → ℝ) → Matrix n m ℝ} {H : (n → ℝ) → Matrix p p ℝ} {hH : ∀ x, (H x).IsSymm}
    {j : Fin (Fintype.card p)} {γ : ℝ} (hγ1 : γ ≤ 1) {x : n → ℝ} {u : m → ℝ}
    (hu : u ∈ spectralFilterAdmissibleSet f g H hH j γ x)
    (i : Fin (Fintype.card p)) (hi : j ≤ i) :
    (1 - γ) * (isHermitian_iff_isSymm.mpr (hH x)).eigenvaluesInc i ≤
      (isHermitian_iff_isSymm.mpr (hH (controlAffineStep f g x u))).eigenvaluesInc i := by
  have h1γ : 0 ≤ 1 - γ := sub_nonneg.mpr hγ1
  have hij_val : j.1 ≤ i.1 := hi
  let s : Fin (Fintype.card p - j.1) := ⟨i.1 - j.1, by have := i.2; omega⟩
  let s' : Fin (Fintype.card (Fin (Fintype.card p - j.1))) :=
    Fin.cast (Fintype.card_fin (Fintype.card p - j.1)).symm s
  let x' := controlAffineStep f g x u
  let Y := selectedEigenvectors H hH j x
  let Λ := selectedEigenvalueDiag H hH j x
  have hΛ_symm : Λ.IsSymm := isSymm_selectedEigenvalueDiag H hH j x
  have hsmul_symm : ((1 - γ) • Λ).IsSymm := hΛ_symm.smul (1 - γ)
  have hΦ_symm : (spectralSafeSubsetFn H hH j x' x).IsSymm :=
    isSymm_spectralSafeSubsetFn H hH j x' x
  have hmono := eigenvaluesInc_mono_of_le hsmul_symm hΦ_symm hu s'
  have hΛ_herm : Λ.IsHermitian := isHermitian_iff_isSymm.mpr hΛ_symm
  have hlhs_smul :
      (isHermitian_iff_isSymm.mpr hsmul_symm).eigenvaluesInc s' =
        (1 - γ) * hΛ_herm.eigenvaluesInc s' :=
    hΛ_herm.eigenvaluesInc_smul_real_of_nonneg h1γ (isHermitian_iff_isSymm.mpr hsmul_symm) s'
  let d : Fin (Fintype.card p - j.1) → ℝ := fun t ↦
    (isHermitian_iff_isSymm.mpr (hH x)).eigenvaluesInc ⟨j.1 + t.1, by omega⟩
  have hd_mono : Monotone d := fun t₁ t₂ ht ↦
    (isHermitian_iff_isSymm.mpr (hH x)).eigenvaluesInc_mono (Nat.add_le_add_left ht j.1)
  have hΛ_eq : Λ = Matrix.diagonal (fun t ↦ (d t : ℝ)) :=
    selectedEigenvalueDiag_eq_diagonal H hH j x
  have hD_herm : (Matrix.diagonal (fun t ↦ (d t : ℝ))).IsHermitian := isHermitian_diagonal _
  have hlhs_diag : hΛ_herm.eigenvaluesInc s' =
      (isHermitian_iff_isSymm.mpr (hH x)).eigenvaluesInc i := by
    rw [IsHermitian.eigenvaluesInc_congr hΛ_eq hΛ_herm hD_herm,
      hD_herm.eigenvaluesInc_diagonal hd_mono s']
    have hcast : Fin.cast (Fintype.card_fin (Fintype.card p - j.1)) s' = s := by
      simp [s']
    rw [hcast]
    dsimp only [d]
    congr 1
    ext
    simp only [s]
    omega
  obtain ⟨_, hinterl⟩ := cauchy_interlacing_orthonormal (hH x')
    (isOrthonormalCols_selectedEigenvectors H hH j x)
  have hup := (hinterl s').2
  have hconj : Yᴴ * H x' * Y = spectralSafeSubsetFn H hH j x' x := by
    simp only [Y, spectralSafeSubsetFn_def, conjTranspose_eq_transpose_of_trivial]
  rw [IsHermitian.eigenvaluesInc_congr hconj
    (isHermitian_conjTranspose_mul_mul Y (isHermitian_iff_isSymm.mpr (hH x')))
    (isHermitian_iff_isSymm.mpr hΦ_symm)] at hup
  have hidx :
      (⟨s'.1 + (Fintype.card p - Fintype.card (Fin (Fintype.card p - j.1))),
        by have := s'.2; omega⟩ : Fin (Fintype.card p)) = i := by
    ext
    simp only [s', s, Fin.val_cast, Fintype.card_fin]
    have := j.2
    omega
  rw [hidx] at hup
  rw [hlhs_smul, hlhs_diag] at hmono
  exact hmono.trans hup

/-- **Geometric lower bound on top ascending eigenvalues** (Theorem 2(iii), Eq. (23)): for `γ ≤ 1`
and any trajectory `(x_k, u_k)` satisfying `x_{k+1} = f(x_k) + g(x_k) u_k` and
`u_k ∈ spectralFilterAdmissibleSet f g H hH j γ (x_k)` (even when `x_0 ∉ \mathcal{S}^{(j)}`),
every index `i ≥ j` and step `k : ℕ` satisfy
`(1 - γ)^k * \lambda_i(H(x_0)) ≤ \lambda_i(H(x_k))`. -/
theorem spectralFilter_eigenvalue_geometric_bound {f : (n → ℝ) → (n → ℝ)}
    {g : (n → ℝ) → Matrix n m ℝ} {H : (n → ℝ) → Matrix p p ℝ} {hH : ∀ x, (H x).IsSymm}
    {j : Fin (Fintype.card p)} {γ : ℝ} (hγ1 : γ ≤ 1)
    {x : ℕ → (n → ℝ)} {u : ℕ → (m → ℝ)}
    (hstep : ∀ k, x (k + 1) = controlAffineStep f g (x k) (u k))
    (hu : ∀ k, u k ∈ spectralFilterAdmissibleSet f g H hH j γ (x k))
    (i : Fin (Fintype.card p)) (hi : j ≤ i) (k : ℕ) :
    (1 - γ) ^ k * (isHermitian_iff_isSymm.mpr (hH (x 0))).eigenvaluesInc i ≤
      (isHermitian_iff_isSymm.mpr (hH (x k))).eigenvaluesInc i := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1γ : 0 ≤ 1 - γ := sub_nonneg.mpr hγ1
    have hmul :
        (1 - γ) ^ (k + 1) * (isHermitian_iff_isSymm.mpr (hH (x 0))).eigenvaluesInc i ≤
          (1 - γ) * (isHermitian_iff_isSymm.mpr (hH (x k))).eigenvaluesInc i := by
      rw [pow_succ', mul_assoc]
      exact mul_le_mul_of_nonneg_left ih h1γ
    have hnext := spectralFilter_eigenvalue_step_bound hγ1 (hu k) i hi
    rw [← hstep k] at hnext
    exact hmul.trans hnext

/-- **Combined statement of the spectral selection main theorem** (Theorem 2): if `H` is
matrix concave, `0 < γ ≤ 1`, and `spectralFilterAdmissibleSet` is nonempty at every state `x`,
then:
1. `\Phi_H` is an SDTE-MCBF for `\mathcal{S}^{(j)}` on `\mathbb{R}^n`;
2. for every `x`, `spectralFilterAdmissibleSet` is convex;
3. every feedback control law selecting inputs in `spectralFilterAdmissibleSet` renders
   `\mathcal{S}^{(j)}` forward invariant; and
4. along any trajectory satisfying the spectral filter constraint, every ascending eigenvalue with
   `i ≥ j` satisfies `(1 - γ)^k * \lambda_i(H(x_0)) ≤ \lambda_i(H(x_k))` for all `k : ℕ`. -/
theorem spectralFilter_main {f : (n → ℝ) → (n → ℝ)} {g : (n → ℝ) → Matrix n m ℝ}
    {H : (n → ℝ) → Matrix p p ℝ} (hH : IsMatrixConcave H) (j : Fin (Fintype.card p))
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hfeas : ∀ x : n → ℝ, (spectralFilterAdmissibleSet f g H hH.isSymm j γ x).Nonempty) :
    IsSDTEMCBF f g (disjunctiveSafeSet H hH.isSymm j) Set.univ
        (spectralSafeSubsetFn H hH.isSymm j) ∧
      (∀ x : n → ℝ, Convex ℝ (spectralFilterAdmissibleSet f g H hH.isSymm j γ x)) ∧
      (∀ κ : (n → ℝ) → (m → ℝ),
        (∀ x, κ x ∈ spectralFilterAdmissibleSet f g H hH.isSymm j γ x) →
          IsForwardInvariant f g κ (disjunctiveSafeSet H hH.isSymm j)) ∧
      (∀ (x : ℕ → (n → ℝ)) (u : ℕ → (m → ℝ)),
        (∀ k, x (k + 1) = controlAffineStep f g (x k) (u k)) →
        (∀ k, u k ∈ spectralFilterAdmissibleSet f g H hH.isSymm j γ (x k)) →
        ∀ i : Fin (Fintype.card p), j ≤ i → ∀ k : ℕ,
          (1 - γ) ^ k * (isHermitian_iff_isSymm.mpr (hH.isSymm (x 0))).eigenvaluesInc i ≤
            (isHermitian_iff_isSymm.mpr (hH.isSymm (x k))).eigenvaluesInc i) :=
  ⟨spectralSafeSubsetFn_isSDTEMCBF hH.isSymm j hγ0 hγ1 hfeas,
    convex_spectralFilterAdmissibleSet f g hH j γ,
    fun _ hκ ↦ spectralFilter_isForwardInvariant hγ1 hκ,
    fun _ _ hstep hu i hi k ↦ spectralFilter_eigenvalue_geometric_bound hγ1 hstep hu i hi k⟩

end SpectralSafetyFilter

end Papers.arxiv_2610_12324
