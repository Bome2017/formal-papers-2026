module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Meiling Wang and Yong Xia, "The Projected Hessian Quantification Theorem: An Exact Duality for
Constrained Eigenvalues", arXiv:2609.18538, https://arxiv.org/abs/2609.18538. Original paper
copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Papers.arxiv_2609_18538.Defs

import PaperLib.Analysis.Matrix.RayleighBound
import PaperLib.LinearAlgebra.Matrix.AlbertSchur
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Preliminaries and Block Decomposition for Constrained Eigenvalues

Formalization of Sections 1--2.1 (and Schur complement preliminaries from Section 2.3) of Meiling
Wang and Yong Xia's *The Projected Hessian Quantification Theorem: An Exact Duality for Constrained
Eigenvalues* (`arXiv:2609.18538`).

## Main declarations

- **Full row rank and orthonormal subspace bases**:
  `Papers.arxiv_2609_18538.hasFullRowRank_iff_rank_eq`,
  `Papers.arxiv_2609_18538.hasFullRowRank_rank_eq`,
  `Papers.arxiv_2609_18538.hasFullRowRank_card_le`,
  `Papers.arxiv_2609_18538.finrank_ker_of_hasFullRowRank`,
  `Papers.arxiv_2609_18538.finrank_range_transpose_of_hasFullRowRank`,
  `Papers.arxiv_2609_18538.isCompl_ker_range_transpose`,
  `Papers.arxiv_2609_18538.exists_isOrthoBasis_of_submodule`,
  `Papers.arxiv_2609_18538.isOrthoBasis_compl_of_hasFullRowRank`,
  `Papers.arxiv_2609_18538.exists_isOrthoBasis_range_transpose_and_ker`.
- **Rayleigh--Ritz variational theorem (`thm:Rayleigh_Ritz`)**:
  `Papers.arxiv_2609_18538.rayleigh_ritz_min`, `Papers.arxiv_2609_18538.rayleigh_ritz_max`,
  `Papers.arxiv_2609_18538.rayleigh_ritz`.
- **Orthogonal decomposition and block representation (`lem:orthogonal_interlacing`)**:
  `Papers.arxiv_2609_18538.lem_orthogonal_interlacing_part1`,
  `Papers.arxiv_2609_18538.lem_orthogonal_interlacing_part2`,
  `Papers.arxiv_2609_18538.lem_orthogonal_interlacing_part3`,
  `Papers.arxiv_2609_18538.lem_orthogonal_interlacing_part4`,
  `Papers.arxiv_2609_18538.lem_orthogonal_interlacing_part5`,
  `Papers.arxiv_2609_18538.lem_orthogonal_interlacing`,
  `Papers.arxiv_2609_18538.posSemidef_conj_blockBasis_iff`.
- **Basic spectral properties of the penalty path (`lem:spectral_bounds`)**:
  `Papers.arxiv_2609_18538.penaltyPath_lipschitz`,
  `Papers.arxiv_2609_18538.penaltyPath_concave`,
  `Papers.arxiv_2609_18538.penaltyPath_monotone`,
  `Papers.arxiv_2609_18538.penaltyPath_le_minEigenvalue`,
  `Papers.arxiv_2609_18538.lem_spectral_bounds`.
- **Positive-definite Schur complement criterion (`lem:schur_psd_criterion`)**:
  `Papers.arxiv_2609_18538.lem_schur_psd_criterion`.

## Source correspondence

- `main5.tex`:
  - `thm:Rayleigh_Ritz` (Section 2.1)
  - `lem:orthogonal_interlacing` (Section 2.1, parts (i)--(v))
  - `lem:spectral_bounds` (Section 2.1)
  - `lem:schur_psd_criterion` (Section 2.3)

## Formalization Notes

None.
-/

public section

open Matrix
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2609_18538

/-! ### 1. Full Row Rank, Orthonormal Bases, and Orthogonal Complements -/

section RankAndBases

private lemma mulVec_dotProduct_mulVec {p q r : ℕ} (B : Matrix (Fin p) (Fin q) ℝ)
    (M : Matrix (Fin p) (Fin p) ℝ) (C : Matrix (Fin p) (Fin r) ℝ)
    (y : Fin q → ℝ) (z : Fin r → ℝ) :
    (B *ᵥ y) ⬝ᵥ (M *ᵥ (C *ᵥ z)) = y ⬝ᵥ ((Bᵀ * M * C) *ᵥ z) := by
  calc
    (B *ᵥ y) ⬝ᵥ (M *ᵥ (C *ᵥ z))
        = (M *ᵥ (C *ᵥ z)) ⬝ᵥ (B *ᵥ y) := dotProduct_comm _ _
    _ = ((M *ᵥ (C *ᵥ z)) ᵥ* B) ⬝ᵥ y := dotProduct_mulVec _ _ _
    _ = (Bᵀ *ᵥ (M *ᵥ (C *ᵥ z))) ⬝ᵥ y := by rw [← mulVec_transpose]
    _ = y ⬝ᵥ (Bᵀ *ᵥ (M *ᵥ (C *ᵥ z))) := dotProduct_comm _ _
    _ = y ⬝ᵥ ((Bᵀ * M * C) *ᵥ z) := by rw [mulVec_mulVec, mulVec_mulVec]

private lemma mulVec_dotProduct_mulVec_one {p q r : ℕ} (B : Matrix (Fin p) (Fin q) ℝ)
    (C : Matrix (Fin p) (Fin r) ℝ) (y : Fin q → ℝ) (z : Fin r → ℝ) :
    (B *ᵥ y) ⬝ᵥ (C *ᵥ z) = y ⬝ᵥ ((Bᵀ * C) *ᵥ z) := by
  simpa only [Matrix.mul_one, one_mulVec] using mulVec_dotProduct_mulVec B 1 C y z

private lemma transpose_mul_eq_zero {p q r : ℕ} {A : Matrix (Fin p) (Fin q) ℝ}
    {B : Matrix (Fin p) (Fin r) ℝ} (h : Aᵀ * B = 0) : Bᵀ * A = 0 := by
  simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] using
    congrArg Matrix.transpose h

variable {m n : ℕ}

/-- Full row rank `A.HasFullRowRank` is equivalent to `A.rank = m` for
`A : Matrix (Fin m) (Fin n) ℝ`. -/
theorem hasFullRowRank_iff_rank_eq (A : Matrix (Fin m) (Fin n) ℝ) :
    A.HasFullRowRank ↔ A.rank = m := by
  rw [Matrix.hasFullRowRank_def, ← LinearMap.range_eq_top]
  constructor
  · intro htop
    rw [Matrix.rank, htop, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  · intro hrank
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [← Matrix.rank, hrank, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

/-- Dot-notation rank characterization from `A.HasFullRowRank`. -/
lemma hasFullRowRank_rank_eq {A : Matrix (Fin m) (Fin n) ℝ} (hA : A.HasFullRowRank) :
    A.rank = m :=
  (hasFullRowRank_iff_rank_eq A).mp hA

/-- Full row rank `A.HasFullRowRank` implies `m ≤ n`. -/
lemma hasFullRowRank_card_le {A : Matrix (Fin m) (Fin n) ℝ} (hA : A.HasFullRowRank) :
    m ≤ n := by
  calc
    m = A.rank := (hasFullRowRank_rank_eq hA).symm
    _ ≤ Fintype.card (Fin n) := A.rank_le_card_width
    _ = n := Fintype.card_fin n

/-- Dimension of `ker A.mulVecLin` is `n - m` when `A : Matrix (Fin m) (Fin n) ℝ` has full row
rank. -/
lemma finrank_ker_of_hasFullRowRank {A : Matrix (Fin m) (Fin n) ℝ} (hA : A.HasFullRowRank) :
    Module.finrank ℝ (LinearMap.ker A.mulVecLin) = n - m := by
  have h := A.mulVecLin.finrank_range_add_finrank_ker
  rw [← Matrix.rank, hasFullRowRank_rank_eq hA, Module.finrank_fintype_fun_eq_card,
    Fintype.card_fin] at h
  omega

/-- Dimension of `range Aᵀ.mulVecLin` is `m` when `A : Matrix (Fin m) (Fin n) ℝ` has full row
rank. -/
lemma finrank_range_transpose_of_hasFullRowRank {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : A.HasFullRowRank) :
    Module.finrank ℝ (LinearMap.range Aᵀ.mulVecLin) = m := by
  rw [← Matrix.rank, Matrix.rank_transpose, hasFullRowRank_rank_eq hA]

/-- `ker A.mulVecLin` and `range Aᵀ.mulVecLin` are complementary subspaces of `Fin n → ℝ`. -/
lemma isCompl_ker_range_transpose (A : Matrix (Fin m) (Fin n) ℝ) :
    IsCompl (LinearMap.ker A.mulVecLin) (LinearMap.range Aᵀ.mulVecLin) := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    A.isCompl_ker_mulVecLin_range_mulVecLin_conjTranspose

/-- Every subspace `S ≤ (Fin n → ℝ)` of dimension `q` admits an orthonormal matrix basis
`V : Matrix (Fin n) (Fin q) ℝ` satisfying `IsOrthoBasis V S`. -/
theorem exists_isOrthoBasis_of_submodule {S : Submodule ℝ (Fin n → ℝ)} {q : ℕ}
    (hq : Module.finrank ℝ S = q) :
    ∃ V : Matrix (Fin n) (Fin q) ℝ, IsOrthoBasis V S := by
  let e : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] (Fin n → ℝ) :=
    (EuclideanSpace.equiv (Fin n) ℝ).toLinearEquiv
  let SE : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := S.comap e.toLinearMap
  have hmap : SE.map e.toLinearMap = S := Submodule.map_comap_eq_self (by simp [e])
  have hfin : Module.finrank ℝ SE = q := by
    have h1 := e.finrank_map_eq SE
    change Module.finrank ℝ (SE.map e.toLinearMap) = Module.finrank ℝ SE at h1
    rw [hmap, hq] at h1
    exact h1.symm
  let b : OrthonormalBasis (Fin q) ℝ SE := (stdOrthonormalBasis ℝ SE).reindex (finCongr hfin)
  let V : Matrix (Fin n) (Fin q) ℝ := Matrix.of fun i j ↦ (b j : EuclideanSpace ℝ (Fin n)).ofLp i
  have hV_col : ∀ j : Fin q, V *ᵥ Pi.single j (1 : ℝ) = (b j : EuclideanSpace ℝ (Fin n)).ofLp := by
    intro j
    ext i
    simp [V, Matrix.mulVec, dotProduct, Pi.single_apply]
  have hV_orth : V.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    ext j k
    rw [Matrix.one_apply]
    have hinner : (Vᵀ * V) j k = ⟪b j, b k⟫_ℝ := by
      rw [Submodule.coe_inner]
      simp only [V, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
        PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [hinner, orthonormal_iff_ite.mp b.orthonormal]
  have hV_range : LinearMap.range V.mulVecLin = S := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rintro _ ⟨y, rfl⟩
      have hy : y = ∑ j : Fin q, y j • Pi.single j (1 : ℝ) := by
        ext k
        simp [Finset.sum_apply, Pi.single_apply]
      rw [hy, map_sum]
      refine Submodule.sum_mem _ fun j _ ↦ ?_
      rw [map_smul, mulVecLin_apply, hV_col j]
      exact Submodule.smul_mem _ _ (b j).2
    · rw [← Matrix.rank, hV_orth.rank_eq, hq]
  exact ⟨V, isOrthoBasis_iff.mpr ⟨hV_orth, hV_range⟩⟩

/-- Any orthonormal bases `U` of `range Aᵀ` and `Z` of `ker A` satisfy `Uᵀ * Z = 0`,
`U * Uᵀ + Z * Zᵀ = 1`, `A * Z = 0`, and `Zᵀ * Aᵀ = 0`. -/
theorem isOrthoBasis_compl_of_hasFullRowRank {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : A.HasFullRowRank) {U : Matrix (Fin n) (Fin m) ℝ} {Z : Matrix (Fin n) (Fin (n - m)) ℝ}
    (hU : IsOrthoBasis U (LinearMap.range Aᵀ.mulVecLin))
    (hZ : IsOrthoBasis Z (LinearMap.ker A.mulVecLin)) :
    Uᵀ * Z = 0 ∧ U * Uᵀ + Z * Zᵀ = 1 ∧ A * Z = 0 ∧ Zᵀ * Aᵀ = 0 := by
  have hmn : m ≤ n := hasFullRowRank_card_le hA
  have hAZ_col : ∀ k : Fin (n - m), A *ᵥ (Z *ᵥ Pi.single k 1) = 0 := fun k ↦ by
    have hmem : Z *ᵥ Pi.single k 1 ∈ LinearMap.range Z.mulVecLin := ⟨Pi.single k 1, rfl⟩
    rw [hZ.2] at hmem
    exact hmem
  have hAZ : A * Z = 0 := by
    ext i k
    have hk := congrFun (hAZ_col k) i
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Pi.single_apply] using hk
  have hZtAt : Zᵀ * Aᵀ = 0 := by
    rw [← Matrix.transpose_mul, hAZ, Matrix.transpose_zero]
  have hUtZ : Uᵀ * Z = 0 := by
    ext j k
    have hUmem : U *ᵥ Pi.single j 1 ∈ LinearMap.range U.mulVecLin := ⟨Pi.single j 1, rfl⟩
    rw [hU.2] at hUmem
    obtain ⟨y, hy⟩ := hUmem
    have hdot : (U *ᵥ Pi.single j 1) ⬝ᵥ (Z *ᵥ Pi.single k 1) = 0 := by
      rw [← hy, mulVecLin_apply, mulVec_dotProduct_mulVec_one, Matrix.transpose_transpose,
        hAZ, zero_mulVec, dotProduct_zero]
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Pi.single_apply] using hdot
  have hZtU : Zᵀ * U = 0 := transpose_mul_eq_zero hUtZ
  have hQ_orth : (blockBasis U Z)ᵀ * blockBasis U Z = 1 := by
    rw [blockBasis_def, Matrix.transpose_fromCols, Matrix.fromRows_mul_fromCols,
      hU.transpose_mul_self, hZ.transpose_mul_self, hUtZ, hZtU,
      ← Matrix.fromBlocks_one]
  let e : Fin m ⊕ Fin (n - m) ≃ Fin n := finSumFinEquiv.trans (finCongr (by omega))
  let Qsq : Matrix (Fin n) (Fin n) ℝ := (blockBasis U Z).submatrix id e.symm
  have hQsq_left : Qsqᵀ * Qsq = 1 := by
    ext i j
    have h1 := congrFun (congrFun hQ_orth (e.symm i)) (e.symm j)
    simpa [Qsq, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply,
      Matrix.one_apply, Equiv.apply_eq_iff_eq] using h1
  have hQsq_right : Qsq * Qsqᵀ = 1 := mul_eq_one_comm.mp hQsq_left
  have hsum : U * Uᵀ + Z * Zᵀ = 1 := by
    rw [← hQsq_right]
    ext i j
    have hesum := Fintype.sum_equiv e (fun x ↦ blockBasis U Z i x * blockBasis U Z j x)
      (fun k ↦ Qsq i k * Qsq j k) (fun x ↦ by simp [Qsq])
    simpa [Matrix.mul_apply, Matrix.transpose_apply, blockBasis_def, Matrix.fromCols_apply_inl,
      Matrix.fromCols_apply_inr, Fintype.sum_sum_type] using hesum
  exact ⟨hUtZ, hsum, hAZ, hZtAt⟩

/-- For any `A : Matrix (Fin m) (Fin n) ℝ` with full row rank, there exist orthonormal bases
`U` of `range Aᵀ` and `Z` of `ker A` satisfying `Uᵀ * Z = 0` and `U * Uᵀ + Z * Zᵀ = 1`. -/
theorem exists_isOrthoBasis_range_transpose_and_ker {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : A.HasFullRowRank) :
    ∃ (U : Matrix (Fin n) (Fin m) ℝ) (Z : Matrix (Fin n) (Fin (n - m)) ℝ),
      IsOrthoBasis U (LinearMap.range Aᵀ.mulVecLin) ∧
      IsOrthoBasis Z (LinearMap.ker A.mulVecLin) ∧
      Uᵀ * Z = 0 ∧
      U * Uᵀ + Z * Zᵀ = 1 := by
  obtain ⟨U, hU⟩ := exists_isOrthoBasis_of_submodule (finrank_range_transpose_of_hasFullRowRank hA)
  obtain ⟨Z, hZ⟩ := exists_isOrthoBasis_of_submodule (finrank_ker_of_hasFullRowRank hA)
  obtain ⟨hUtZ, hsum, _, _⟩ := isOrthoBasis_compl_of_hasFullRowRank hA hU hZ
  exact ⟨U, Z, hU, hZ, hUtZ, hsum⟩

end RankAndBases

/-! ### 2. Rayleigh--Ritz Theorem (`thm:Rayleigh_Ritz`) -/

section RayleighRitz

variable {d : ℕ} [NeZero d]

/-- **Rayleigh--Ritz Theorem (minimum form, `thm:Rayleigh_Ritz`)**: for `M ∈ 𝕊ᵈ` in positive
dimension, `(Matrix.isHermitian_iff_isSymm.mpr hM).minEigenvalue` (= `Matrix.minEigenvalue M`)
is the minimum of `xᵀ M x` over unit vectors `‖x‖ = 1`. -/
theorem rayleigh_ritz_min {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsSymm) :
    IsLeast ((fun x : Fin d → ℝ ↦ x ⬝ᵥ (M *ᵥ x)) '' {x : Fin d → ℝ | euclidNorm x = 1})
        (Matrix.isHermitian_iff_isSymm.mpr hM).minEigenvalue ∧
      Matrix.minEigenvalue M = (Matrix.isHermitian_iff_isSymm.mpr hM).minEigenvalue := by
  have hHerm : M.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hM
  have hEq : Matrix.minEigenvalue M = hHerm.minEigenvalue :=
    Matrix.minEigenvalue_eq_isHermitian_minEigenvalue hHerm
  obtain ⟨v₀, hv₀, hv₀_eq⟩ := Matrix.exists_unit_dotProduct_eq_minEigenvalue M
  refine ⟨⟨⟨v₀, euclidNorm_eq_one_iff_dotProduct.mpr hv₀, hv₀_eq.trans hEq⟩, ?_⟩, hEq⟩
  rintro _ ⟨x, hx, rfl⟩
  exact hEq ▸ Matrix.minEigenvalue_le_dotProduct M (euclidNorm_eq_one_iff_dotProduct.mp hx)

/-- **Rayleigh--Ritz Theorem (maximum form, `thm:Rayleigh_Ritz`)**: for `M ∈ 𝕊ᵈ` in positive
dimension, `(Matrix.isHermitian_iff_isSymm.mpr hM).maxEigenvalue` (= `maxEigenvalue M`)
is the maximum of `xᵀ M x` over unit vectors `‖x‖ = 1`. -/
theorem rayleigh_ritz_max {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsSymm) :
    IsGreatest ((fun x : Fin d → ℝ ↦ x ⬝ᵥ (M *ᵥ x)) '' {x : Fin d → ℝ | euclidNorm x = 1})
        (Matrix.isHermitian_iff_isSymm.mpr hM).maxEigenvalue ∧
      maxEigenvalue M = (Matrix.isHermitian_iff_isSymm.mpr hM).maxEigenvalue := by
  have hHerm : M.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hM
  have hEq : maxEigenvalue M = hHerm.maxEigenvalue :=
    maxEigenvalue_eq_isHermitian_maxEigenvalue hHerm
  obtain ⟨v₀, hv₀, hv₀_eq⟩ := exists_unit_dotProduct_eq_maxEigenvalue M
  refine ⟨⟨⟨v₀, euclidNorm_eq_one_iff_dotProduct.mpr hv₀, hv₀_eq.trans hEq⟩, ?_⟩, hEq⟩
  rintro _ ⟨x, hx, rfl⟩
  exact hEq ▸ dotProduct_le_maxEigenvalue M (euclidNorm_eq_one_iff_dotProduct.mp hx)

/-- **Rayleigh--Ritz Theorem (`thm:Rayleigh_Ritz`)**: combined minimum and maximum variational
characterizations of extremal eigenvalues of `M ∈ 𝕊ᵈ`. -/
theorem rayleigh_ritz {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsSymm) :
    IsLeast ((fun x : Fin d → ℝ ↦ x ⬝ᵥ (M *ᵥ x)) '' {x : Fin d → ℝ | euclidNorm x = 1})
        (Matrix.minEigenvalue M) ∧
      IsGreatest ((fun x : Fin d → ℝ ↦ x ⬝ᵥ (M *ᵥ x)) '' {x : Fin d → ℝ | euclidNorm x = 1})
        (maxEigenvalue M) ∧
      Matrix.minEigenvalue M = (Matrix.isHermitian_iff_isSymm.mpr hM).minEigenvalue ∧
      maxEigenvalue M = (Matrix.isHermitian_iff_isSymm.mpr hM).maxEigenvalue := by
  obtain ⟨hmin, heqMin⟩ := rayleigh_ritz_min hM
  obtain ⟨hmax, heqMax⟩ := rayleigh_ritz_max hM
  exact ⟨heqMin ▸ hmin, heqMax ▸ hmax, heqMin, heqMax⟩

end RayleighRitz

/-! ### 3. Orthogonal Decomposition and Block Representation (`lem:orthogonal_interlacing`) -/

section OrthogonalInterlacing

variable {m n : ℕ}

/-- **Part (i) of `lem:orthogonal_interlacing`**: `Q = [U, Z]` is orthogonal
(`Qᵀ * Q = 1`, `Q * Qᵀ = 1`, `Q.mulVec` bijective), `Σ = A U` is nonsingular (`IsUnit Σ`), and
`C = Σᵀ Σ ≻ 0`. -/
theorem lem_orthogonal_interlacing_part1 {A : Matrix (Fin m) (Fin n) ℝ} (hA : A.HasFullRowRank)
    {U : Matrix (Fin n) (Fin m) ℝ} {Z : Matrix (Fin n) (Fin (n - m)) ℝ}
    (hU : IsOrthoBasis U (LinearMap.range Aᵀ.mulVecLin))
    (hZ : IsOrthoBasis Z (LinearMap.ker A.mulVecLin)) :
    (blockBasis U Z)ᵀ * blockBasis U Z = 1 ∧
      blockBasis U Z * (blockBasis U Z)ᵀ = 1 ∧
      Function.Bijective (blockBasis U Z).mulVec ∧
      IsUnit (blockSigma A U) ∧
      ((blockSigma A U)ᵀ * blockSigma A U).PosDef := by
  obtain ⟨hUtZ, hsum, _, _⟩ := isOrthoBasis_compl_of_hasFullRowRank hA hU hZ
  have hZtU : Zᵀ * U = 0 := transpose_mul_eq_zero hUtZ
  have hQleft : (blockBasis U Z)ᵀ * blockBasis U Z = 1 := by
    rw [blockBasis_def, Matrix.transpose_fromCols, Matrix.fromRows_mul_fromCols,
      hU.transpose_mul_self, hZ.transpose_mul_self, hUtZ, hZtU, ← Matrix.fromBlocks_one]
  have hQright : blockBasis U Z * (blockBasis U Z)ᵀ = 1 := by
    rw [blockBasis_def, Matrix.transpose_fromCols, Matrix.fromCols_mul_fromRows]
    exact hsum
  have hQbij : Function.Bijective (blockBasis U Z).mulVec := by
    refine Function.bijective_iff_has_inverse.mpr ⟨(blockBasis U Z)ᵀ.mulVec, fun w ↦ ?_, fun x ↦ ?_⟩
    · rw [mulVec_mulVec, hQleft, one_mulVec]
    · rw [mulVec_mulVec, hQright, one_mulVec]
  have hSigmaInj : Function.Injective (blockSigma A U).mulVec := by
    intro y₁ y₂ hy
    have hsub : (blockSigma A U) *ᵥ (y₁ - y₂) = 0 := by rw [mulVec_sub, hy, sub_self]
    have hAU : A *ᵥ (U *ᵥ (y₁ - y₂)) = 0 := by
      simpa only [blockSigma_def, mulVec_mulVec] using hsub
    have hker : U *ᵥ (y₁ - y₂) ∈ LinearMap.ker A.mulVecLin := hAU
    have hrange : U *ᵥ (y₁ - y₂) ∈ LinearMap.range Aᵀ.mulVecLin := by
      rw [← hU.2]
      exact ⟨y₁ - y₂, rfl⟩
    have hzero : U *ᵥ (y₁ - y₂) = 0 :=
      Submodule.disjoint_def.mp (isCompl_ker_range_transpose A).disjoint _ hker hrange
    exact sub_eq_zero.mp <|
      hU.isOrthonormalCols.mulVec_injective (by simpa only [mulVec_zero] using hzero)
  have hC : ((blockSigma A U)ᵀ * blockSigma A U).PosDef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.PosDef.conjTranspose_mul_self (blockSigma A U) hSigmaInj
  have hdetC : (blockSigma A U).det ^ 2 ≠ 0 := by
    have hd := hC.det_pos.ne'
    simpa only [Matrix.det_mul, Matrix.det_transpose, sq] using hd
  have hSigmaUnit : IsUnit (blockSigma A U) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr fun h ↦ hdetC (by simp [h]))
  exact ⟨hQleft, hQright, hQbij, hSigmaUnit, hC⟩

/-- **Part (ii) of `lem:orthogonal_interlacing`**: unique decomposition
`x = U y + Z z` with `y = Uᵀ x`, `z = Zᵀ x`, `A x = Σ y`, and `‖x‖² = ‖y‖² + ‖z‖²`. -/
theorem lem_orthogonal_interlacing_part2 {A : Matrix (Fin m) (Fin n) ℝ} (hA : A.HasFullRowRank)
    {U : Matrix (Fin n) (Fin m) ℝ} {Z : Matrix (Fin n) (Fin (n - m)) ℝ}
    (hU : IsOrthoBasis U (LinearMap.range Aᵀ.mulVecLin))
    (hZ : IsOrthoBasis Z (LinearMap.ker A.mulVecLin)) (x : Fin n → ℝ) :
    (∃! p : (Fin m → ℝ) × (Fin (n - m) → ℝ), x = U *ᵥ p.1 + Z *ᵥ p.2) ∧
      x = U *ᵥ (Uᵀ *ᵥ x) + Z *ᵥ (Zᵀ *ᵥ x) ∧
      A *ᵥ x = blockSigma A U *ᵥ (Uᵀ *ᵥ x) ∧
      euclidNorm x ^ 2 = euclidNorm (Uᵀ *ᵥ x) ^ 2 + euclidNorm (Zᵀ *ᵥ x) ^ 2 := by
  obtain ⟨hUtZ, hsum, hAZ, _⟩ := isOrthoBasis_compl_of_hasFullRowRank hA hU hZ
  have hZtU : Zᵀ * U = 0 := transpose_mul_eq_zero hUtZ
  have hx_eq : x = U *ᵥ (Uᵀ *ᵥ x) + Z *ᵥ (Zᵀ *ᵥ x) := by
    calc
      x = (1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ x := (one_mulVec x).symm
      _ = (U * Uᵀ + Z * Zᵀ) *ᵥ x := by rw [hsum]
      _ = U *ᵥ (Uᵀ *ᵥ x) + Z *ᵥ (Zᵀ *ᵥ x) := by rw [add_mulVec, mulVec_mulVec, mulVec_mulVec]
  have huniq : ∀ p : (Fin m → ℝ) × (Fin (n - m) → ℝ),
      x = U *ᵥ p.1 + Z *ᵥ p.2 → p = (Uᵀ *ᵥ x, Zᵀ *ᵥ x) := by
    rintro ⟨y', z'⟩ hp
    have hy' : Uᵀ *ᵥ x = y' := by
      rw [hp, mulVec_add, mulVec_mulVec, mulVec_mulVec, hU.transpose_mul_self, hUtZ,
        one_mulVec, zero_mulVec, add_zero]
    have hz' : Zᵀ *ᵥ x = z' := by
      rw [hp, mulVec_add, mulVec_mulVec, mulVec_mulVec, hZtU, hZ.transpose_mul_self,
        zero_mulVec, one_mulVec, zero_add]
    exact Prod.ext hy'.symm hz'.symm
  have hAx : A *ᵥ x = blockSigma A U *ᵥ (Uᵀ *ᵥ x) := by
    conv_lhs => rw [hx_eq]
    rw [mulVec_add, mulVec_mulVec _ A U, mulVec_mulVec _ A Z, hAZ, zero_mulVec, add_zero,
      blockSigma_def]
  have hnorm : euclidNorm x ^ 2 = euclidNorm (Uᵀ *ᵥ x) ^ 2 + euclidNorm (Zᵀ *ᵥ x) ^ 2 := by
    rw [euclidNorm_sq, euclidNorm_sq, euclidNorm_sq]
    calc
      x ⬝ᵥ x = x ⬝ᵥ ((U * Uᵀ + Z * Zᵀ) *ᵥ x) := by rw [hsum, one_mulVec]
      _ = x ⬝ᵥ (U *ᵥ (Uᵀ *ᵥ x)) + x ⬝ᵥ (Z *ᵥ (Zᵀ *ᵥ x)) := by
          rw [add_mulVec, dotProduct_add, mulVec_mulVec, mulVec_mulVec]
      _ = (Uᵀ *ᵥ x) ⬝ᵥ (Uᵀ *ᵥ x) + (Zᵀ *ᵥ x) ⬝ᵥ (Zᵀ *ᵥ x) := by
          rw [dotProduct_mulVec x U, ← mulVec_transpose,
            dotProduct_mulVec x Z, ← mulVec_transpose]
  exact ⟨⟨(Uᵀ *ᵥ x, Zᵀ *ᵥ x), hx_eq, huniq⟩, hx_eq, hAx, hnorm⟩

/-- **Part (iii) of `lem:orthogonal_interlacing`**: quadratic form decomposition
`xᵀ (H + ρ Aᵀ A) x = yᵀ (B + ρ C) y + 2 yᵀ E z + zᵀ D z`. -/
theorem lem_orthogonal_interlacing_part3 {A : Matrix (Fin m) (Fin n) ℝ} (hA : A.HasFullRowRank)
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm)
    {U : Matrix (Fin n) (Fin m) ℝ} {Z : Matrix (Fin n) (Fin (n - m)) ℝ}
    (hU : IsOrthoBasis U (LinearMap.range Aᵀ.mulVecLin))
    (hZ : IsOrthoBasis Z (LinearMap.ker A.mulVecLin))
    (y : Fin m → ℝ) (z : Fin (n - m) → ℝ) (ρ : ℝ) :
    let x := U *ᵥ y + Z *ᵥ z
    x ⬝ᵥ ((H + ρ • (Aᵀ * A)) *ᵥ x) =
      y ⬝ᵥ ((Uᵀ * H * U + ρ • ((blockSigma A U)ᵀ * blockSigma A U)) *ᵥ y) +
        2 * (y ⬝ᵥ ((Uᵀ * H * Z) *ᵥ z)) +
        z ⬝ᵥ ((Zᵀ * H * Z) *ᵥ z) := by
  intro x
  obtain ⟨_, _, hAZ, _⟩ := isOrthoBasis_compl_of_hasFullRowRank hA hU hZ
  have hAx : A *ᵥ x = blockSigma A U *ᵥ y := by
    simp only [x, mulVec_add, mulVec_mulVec, hAZ, zero_mulVec, add_zero, blockSigma_def]
  have hquadA : x ⬝ᵥ ((Aᵀ * A) *ᵥ x) = y ⬝ᵥ (((blockSigma A U)ᵀ * blockSigma A U) *ᵥ y) := by
    calc
      x ⬝ᵥ ((Aᵀ * A) *ᵥ x) = x ⬝ᵥ (Aᵀ *ᵥ (A *ᵥ x)) := by rw [mulVec_mulVec]
      _ = (A *ᵥ x) ⬝ᵥ (A *ᵥ x) := by
          rw [dotProduct_mulVec, ← mulVec_transpose, Matrix.transpose_transpose]
      _ = (blockSigma A U *ᵥ y) ⬝ᵥ (blockSigma A U *ᵥ y) := by rw [hAx]
      _ = y ⬝ᵥ (((blockSigma A U)ᵀ * blockSigma A U) *ᵥ y) :=
          mulVec_dotProduct_mulVec_one (blockSigma A U) (blockSigma A U) y y
  have hcross : (Z *ᵥ z) ⬝ᵥ (H *ᵥ (U *ᵥ y)) = y ⬝ᵥ ((Uᵀ * H * Z) *ᵥ z) := by
    calc
      (Z *ᵥ z) ⬝ᵥ (H *ᵥ (U *ᵥ y)) = ((Z *ᵥ z) ᵥ* H) ⬝ᵥ (U *ᵥ y) := dotProduct_mulVec _ _ _
      _ = (H *ᵥ (Z *ᵥ z)) ⬝ᵥ (U *ᵥ y) := by rw [← mulVec_transpose, hH.eq]
      _ = (U *ᵥ y) ⬝ᵥ (H *ᵥ (Z *ᵥ z)) := dotProduct_comm _ _
      _ = y ⬝ᵥ ((Uᵀ * H * Z) *ᵥ z) := mulVec_dotProduct_mulVec U H Z y z
  have hquadH : x ⬝ᵥ (H *ᵥ x) =
      y ⬝ᵥ ((Uᵀ * H * U) *ᵥ y) + 2 * (y ⬝ᵥ ((Uᵀ * H * Z) *ᵥ z)) + z ⬝ᵥ ((Zᵀ * H * Z) *ᵥ z) := by
    simp only [x, mulVec_add, dotProduct_add, add_dotProduct]
    rw [mulVec_dotProduct_mulVec U H U y y, mulVec_dotProduct_mulVec U H Z y z,
      hcross, mulVec_dotProduct_mulVec Z H Z z z]
    ring
  rw [add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul, hquadH, hquadA,
    add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
  ring

/-- **Part (iv) of `lem:orthogonal_interlacing`**: block matrix representation
`Qᵀ * (H + ρ Aᵀ A) * Q = [[B + ρ C, E], [Eᵀ, D]]`. -/
theorem lem_orthogonal_interlacing_part4 {A : Matrix (Fin m) (Fin n) ℝ} (hA : A.HasFullRowRank)
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm)
    {U : Matrix (Fin n) (Fin m) ℝ} {Z : Matrix (Fin n) (Fin (n - m)) ℝ}
    (hU : IsOrthoBasis U (LinearMap.range Aᵀ.mulVecLin))
    (hZ : IsOrthoBasis Z (LinearMap.ker A.mulVecLin)) (ρ : ℝ) :
    (blockBasis U Z)ᵀ * (H + ρ • (Aᵀ * A)) * blockBasis U Z =
      Matrix.fromBlocks (Uᵀ * H * U + ρ • ((blockSigma A U)ᵀ * blockSigma A U))
        (Uᵀ * H * Z) (Uᵀ * H * Z)ᵀ (Zᵀ * H * Z) := by
  obtain ⟨_, _, hAZ, hZtAt⟩ := isOrthoBasis_compl_of_hasFullRowRank hA hU hZ
  have hQAtAQ : (blockBasis U Z)ᵀ * (Aᵀ * A) * blockBasis U Z =
      Matrix.fromBlocks ((blockSigma A U)ᵀ * blockSigma A U) 0 0 0 := by
    rw [blockBasis_def, Matrix.transpose_fromCols, Matrix.fromRows_mul,
      Matrix.fromRows_mul_fromCols]
    congr 1
    · rw [← Matrix.mul_assoc Uᵀ Aᵀ A, Matrix.mul_assoc (Uᵀ * Aᵀ) A U,
        ← Matrix.transpose_mul A U, blockSigma_def, ← Matrix.mul_assoc]
    · simp only [Matrix.mul_assoc, hAZ, Matrix.mul_zero]
    · rw [← Matrix.mul_assoc Zᵀ Aᵀ A, hZtAt, Matrix.zero_mul, Matrix.zero_mul]
    · rw [← Matrix.mul_assoc Zᵀ Aᵀ A, hZtAt, Matrix.zero_mul, Matrix.zero_mul]
  have hQHQ : (blockBasis U Z)ᵀ * H * blockBasis U Z =
      Matrix.fromBlocks (Uᵀ * H * U) (Uᵀ * H * Z) (Uᵀ * H * Z)ᵀ (Zᵀ * H * Z) := by
    rw [blockBasis_def, Matrix.transpose_fromCols, Matrix.fromRows_mul,
      Matrix.fromRows_mul_fromCols]
    congr 1
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hH.eq,
      Matrix.mul_assoc]
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hQHQ, hQAtAQ,
    Matrix.fromBlocks_smul, Matrix.fromBlocks_add]
  simp

/-- Congruence equivalence `(Qᵀ * M * Q).PosSemidef ↔ M.PosSemidef` for `Q = blockBasis U Z`. -/
theorem posSemidef_conj_blockBasis_iff {A : Matrix (Fin m) (Fin n) ℝ} (hA : A.HasFullRowRank)
    {U : Matrix (Fin n) (Fin m) ℝ} {Z : Matrix (Fin n) (Fin (n - m)) ℝ}
    (hU : IsOrthoBasis U (LinearMap.range Aᵀ.mulVecLin))
    (hZ : IsOrthoBasis Z (LinearMap.ker A.mulVecLin)) (M : Matrix (Fin n) (Fin n) ℝ) :
    ((blockBasis U Z)ᵀ * M * blockBasis U Z).PosSemidef ↔ M.PosSemidef := by
  let Q := blockBasis U Z
  obtain ⟨_, hQright, _, _, _⟩ := lem_orthogonal_interlacing_part1 hA hU hZ
  constructor
  · intro hQMQ
    have hconj : (Q * (Qᵀ * M * Q) * Qᵀ).PosSemidef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using
        hQMQ.mul_mul_conjTranspose_same Q
    have heq : Q * (Qᵀ * M * Q) * Qᵀ = M := by
      calc
        Q * (Qᵀ * M * Q) * Qᵀ = (Q * Qᵀ) * M * (Q * Qᵀ) := by
            simp only [Matrix.mul_assoc]
        _ = M := by rw [hQright, Matrix.one_mul, Matrix.mul_one]
    rwa [heq] at hconj
  · intro hM
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hM.conjTranspose_mul_mul_same Q

/-- **Part (v) of `lem:orthogonal_interlacing`**: reduced-space variational identity
`λ_min(Zᵀ H Z) = min { xᵀ H x | x ∈ ker A, ‖x‖ = 1 }`. -/
theorem lem_orthogonal_interlacing_part5 (hmn : m < n)
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm)
    {A : Matrix (Fin m) (Fin n) ℝ} {Z : Matrix (Fin n) (Fin (n - m)) ℝ}
    (hZ : IsOrthoBasis Z (LinearMap.ker A.mulVecLin)) :
    IsLeast ((fun x : Fin n → ℝ ↦ x ⬝ᵥ (H *ᵥ x)) ''
        {x : Fin n → ℝ | A *ᵥ x = 0 ∧ euclidNorm x = 1})
      (Matrix.minEigenvalue (Zᵀ * H * Z)) := by
  have : NeZero (n - m) := ⟨Nat.sub_ne_zero_of_lt hmn⟩
  have hD_symm : (Zᵀ * H * Z).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hH.eq, Matrix.mul_assoc]
  obtain ⟨⟨⟨w₀, hw₀, hw₀_eq⟩, hw₀_le⟩, heq⟩ := rayleigh_ritz_min hD_symm
  have hZ_unit : ∀ w : Fin (n - m) → ℝ, euclidNorm (Z *ᵥ w) = euclidNorm w := fun w ↦ by
    rw [euclidNorm_eq_sqrt_dotProduct, euclidNorm_eq_sqrt_dotProduct]
    congr 1
    calc
      (Z *ᵥ w) ⬝ᵥ (Z *ᵥ w) = w ⬝ᵥ ((Zᵀ * Z) *ᵥ w) :=
          mulVec_dotProduct_mulVec_one Z Z w w
      _ = w ⬝ᵥ w := by rw [hZ.transpose_mul_self, one_mulVec]
  have hZ_ker : ∀ w : Fin (n - m) → ℝ, A *ᵥ (Z *ᵥ w) = 0 := fun w ↦ by
    have hmem : Z *ᵥ w ∈ LinearMap.range Z.mulVecLin := ⟨w, rfl⟩
    rw [hZ.2] at hmem
    exact hmem
  have hZ_quad : ∀ w : Fin (n - m) → ℝ, (Z *ᵥ w) ⬝ᵥ (H *ᵥ (Z *ᵥ w)) = w ⬝ᵥ ((Zᵀ * H * Z) *ᵥ w) :=
    fun w ↦ mulVec_dotProduct_mulVec Z H Z w w
  refine ⟨?_, ?_⟩
  · refine ⟨Z *ᵥ w₀, ⟨hZ_ker w₀, (hZ_unit w₀).trans hw₀⟩, ?_⟩
    dsimp only
    dsimp only at hw₀_eq
    rw [hZ_quad w₀, hw₀_eq, heq]
  · rintro _ ⟨x, ⟨hxker, hxnorm⟩, rfl⟩
    have hxrange : x ∈ LinearMap.range Z.mulVecLin := by
      rw [hZ.2]
      exact hxker
    obtain ⟨w, hw⟩ := hxrange
    rw [mulVecLin_apply] at hw
    subst hw
    dsimp only
    rw [hZ_quad w, heq]
    exact hw₀_le ⟨w, (hZ_unit w).symm.trans hxnorm, rfl⟩

/-- **Orthogonal Decomposition and Block Representation (`lem:orthogonal_interlacing`)**:
combines parts (i)--(v) for orthonormal bases `U` of `range Aᵀ` and `Z` of `ker A`. -/
theorem lem_orthogonal_interlacing {A : Matrix (Fin m) (Fin n) ℝ} (hA : A.HasFullRowRank)
    (hmn : m < n) {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm)
    {U : Matrix (Fin n) (Fin m) ℝ} {Z : Matrix (Fin n) (Fin (n - m)) ℝ}
    (hU : IsOrthoBasis U (LinearMap.range Aᵀ.mulVecLin))
    (hZ : IsOrthoBasis Z (LinearMap.ker A.mulVecLin)) :
    ((blockBasis U Z)ᵀ * blockBasis U Z = 1 ∧
      blockBasis U Z * (blockBasis U Z)ᵀ = 1 ∧
      Function.Bijective (blockBasis U Z).mulVec ∧
      IsUnit (blockSigma A U) ∧
      ((blockSigma A U)ᵀ * blockSigma A U).PosDef) ∧
    (∀ x : Fin n → ℝ,
      (∃! p : (Fin m → ℝ) × (Fin (n - m) → ℝ), x = U *ᵥ p.1 + Z *ᵥ p.2) ∧
      x = U *ᵥ (Uᵀ *ᵥ x) + Z *ᵥ (Zᵀ *ᵥ x) ∧
      A *ᵥ x = blockSigma A U *ᵥ (Uᵀ *ᵥ x) ∧
      euclidNorm x ^ 2 = euclidNorm (Uᵀ *ᵥ x) ^ 2 + euclidNorm (Zᵀ *ᵥ x) ^ 2) ∧
    (∀ (y : Fin m → ℝ) (z : Fin (n - m) → ℝ) (ρ : ℝ),
      let x := U *ᵥ y + Z *ᵥ z
      x ⬝ᵥ ((H + ρ • (Aᵀ * A)) *ᵥ x) =
        y ⬝ᵥ ((Uᵀ * H * U + ρ • ((blockSigma A U)ᵀ * blockSigma A U)) *ᵥ y) +
          2 * (y ⬝ᵥ ((Uᵀ * H * Z) *ᵥ z)) +
          z ⬝ᵥ ((Zᵀ * H * Z) *ᵥ z)) ∧
    (∀ ρ : ℝ,
      (blockBasis U Z)ᵀ * (H + ρ • (Aᵀ * A)) * blockBasis U Z =
        Matrix.fromBlocks (Uᵀ * H * U + ρ • ((blockSigma A U)ᵀ * blockSigma A U))
          (Uᵀ * H * Z) (Uᵀ * H * Z)ᵀ (Zᵀ * H * Z)) ∧
    IsLeast ((fun x : Fin n → ℝ ↦ x ⬝ᵥ (H *ᵥ x)) ''
        {x : Fin n → ℝ | A *ᵥ x = 0 ∧ euclidNorm x = 1})
      (Matrix.minEigenvalue (Zᵀ * H * Z)) :=
  ⟨lem_orthogonal_interlacing_part1 hA hU hZ,
   lem_orthogonal_interlacing_part2 hA hU hZ,
   lem_orthogonal_interlacing_part3 hA hH hU hZ,
   lem_orthogonal_interlacing_part4 hA hH hU hZ,
   lem_orthogonal_interlacing_part5 hmn hH hZ⟩

end OrthogonalInterlacing

/-! ### 4. Basic Spectral Properties of the Penalty Function (`lem:spectral_bounds`) -/

section SpectralBounds

variable {m n : ℕ}

private lemma dotProduct_transpose_mul_self_nonneg (A : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) :
    0 ≤ x ⬝ᵥ ((Aᵀ * A) *ᵥ x) := by
  have h : x ⬝ᵥ ((Aᵀ * A) *ᵥ x) = (A *ᵥ x) ⬝ᵥ (A *ᵥ x) := by
    rw [← mulVec_mulVec, dotProduct_comm x, dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]
  rw [h]
  exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _

private lemma penaltyPath_fin_zero (H : Matrix (Fin 0) (Fin 0) ℝ) (A : Matrix (Fin m) (Fin 0) ℝ)
    (ρ : ℝ) : penaltyPath H A ρ = 0 := by
  rw [penaltyPath_def, Matrix.minEigenvalue_def]
  have hempty : (Set.range fun v : {v : Fin 0 → ℝ // v ⬝ᵥ v = 1} ↦
      v.1 ⬝ᵥ ((H + ρ • (Aᵀ * A)) *ᵥ v.1)) = ∅ := by
    ext r
    simp only [Set.mem_range, Set.mem_empty_iff_false, iff_false, not_exists]
    rintro ⟨v, hv⟩
    have h0 : v ⬝ᵥ v = 0 := by simp
    linarith
  rw [hempty, Real.sInf_empty]

/-- The penalty path `ρ ↦ λ_min(H + ρ Aᵀ A)` is nondecreasing on `ℝ`. -/
theorem penaltyPath_monotone (H : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    Monotone (penaltyPath H A) := by
  intro ρ₁ ρ₂ hρ
  by_cases hn : n = 0
  · subst hn
    rw [penaltyPath_fin_zero, penaltyPath_fin_zero]
  · have : NeZero n := ⟨hn⟩
    obtain ⟨x, hx, hx_eq⟩ := Matrix.exists_unit_dotProduct_eq_minEigenvalue (H + ρ₂ • (Aᵀ * A))
    rw [penaltyPath_def, penaltyPath_def, ← hx_eq]
    refine (Matrix.minEigenvalue_le_dotProduct (H + ρ₁ • (Aᵀ * A)) hx).trans ?_
    simp only [add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
    have hnn := dotProduct_transpose_mul_self_nonneg A x
    linarith [mul_le_mul_of_nonneg_right hρ hnn]

/-- The penalty path `ρ ↦ λ_min(H + ρ Aᵀ A)` is concave on `ℝ`. -/
theorem penaltyPath_concave (H : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    ConcaveOn ℝ Set.univ (penaltyPath H A) := by
  refine ⟨convex_univ, fun ρ₁ _ ρ₂ _ a b ha hb hab ↦ ?_⟩
  by_cases hn : n = 0
  · subst hn
    simp [penaltyPath_fin_zero]
  · have : NeZero n := ⟨hn⟩
    set ρ := a • ρ₁ + b • ρ₂
    obtain ⟨x, hx, hx_eq⟩ := Matrix.exists_unit_dotProduct_eq_minEigenvalue (H + ρ • (Aᵀ * A))
    have hq₁ : penaltyPath H A ρ₁ ≤ x ⬝ᵥ ((H + ρ₁ • (Aᵀ * A)) *ᵥ x) := by
      rw [penaltyPath_def]
      exact Matrix.minEigenvalue_le_dotProduct _ hx
    have hq₂ : penaltyPath H A ρ₂ ≤ x ⬝ᵥ ((H + ρ₂ • (Aᵀ * A)) *ᵥ x) := by
      rw [penaltyPath_def]
      exact Matrix.minEigenvalue_le_dotProduct _ hx
    have hlin : a • penaltyPath H A ρ₁ + b • penaltyPath H A ρ₂ ≤
        a * (x ⬝ᵥ ((H + ρ₁ • (Aᵀ * A)) *ᵥ x)) + b * (x ⬝ᵥ ((H + ρ₂ • (Aᵀ * A)) *ᵥ x)) := by
      simp only [smul_eq_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hq₁ ha) (mul_le_mul_of_nonneg_left hq₂ hb)
    refine hlin.trans_eq ?_
    rw [penaltyPath_def, ← hx_eq]
    simp only [ρ, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
    calc
      a * (x ⬝ᵥ (H *ᵥ x) + ρ₁ * (x ⬝ᵥ ((Aᵀ * A) *ᵥ x))) +
          b * (x ⬝ᵥ (H *ᵥ x) + ρ₂ * (x ⬝ᵥ ((Aᵀ * A) *ᵥ x)))
          = (a + b) * (x ⬝ᵥ (H *ᵥ x)) +
              (a * ρ₁ + b * ρ₂) * (x ⬝ᵥ ((Aᵀ * A) *ᵥ x)) := by ring
      _ = x ⬝ᵥ (H *ᵥ x) + (a * ρ₁ + b * ρ₂) * (x ⬝ᵥ ((Aᵀ * A) *ᵥ x)) := by
          rw [hab, one_mul]

/-- The penalty path `ρ ↦ λ_min(H + ρ Aᵀ A)` is globally Lipschitz with Lipschitz constant
`Matrix.spectralNorm (Aᵀ * A)`. -/
theorem penaltyPath_lipschitz (H : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    LipschitzWith (Real.toNNReal (Matrix.spectralNorm (Aᵀ * A))) (penaltyPath H A) := by
  refine LipschitzWith.of_dist_le_mul fun ρ₁ ρ₂ ↦ ?_
  rw [Real.coe_toNNReal _ (Matrix.spectralNorm_nonneg _), Real.dist_eq, Real.dist_eq]
  by_cases hn : n = 0
  · subst hn
    rw [penaltyPath_fin_zero, penaltyPath_fin_zero, sub_self, abs_zero]
    exact mul_nonneg (Matrix.spectralNorm_nonneg _) (abs_nonneg _)
  · have : NeZero n := ⟨hn⟩
    have hAtA_psd : (Aᵀ * A).PosSemidef := Matrix.posSemidef_transpose_mul_self A
    have hnorm_eq : Matrix.spectralNorm (Aᵀ * A) = hAtA_psd.isHermitian.maxEigenvalue := by
      rw [Matrix.spectralNorm_eq_l2OpNorm, hAtA_psd.l2_opNorm_eq_maxEigenvalue]
    have hquad_le : ∀ x : Fin n → ℝ, x ⬝ᵥ x = 1 →
        x ⬝ᵥ ((Aᵀ * A) *ᵥ x) ≤ Matrix.spectralNorm (Aᵀ * A) := fun x hx ↦ by
      rw [hnorm_eq]
      simpa [hx] using hAtA_psd.isHermitian.dotProduct_le_maxEigenvalue_mul x
    have hhalf : ∀ r₁ r₂ : ℝ,
        penaltyPath H A r₁ - penaltyPath H A r₂ ≤
          Matrix.spectralNorm (Aᵀ * A) * |r₁ - r₂| := by
      intro r₁ r₂
      obtain ⟨x, hx, hx_eq⟩ := Matrix.exists_unit_dotProduct_eq_minEigenvalue (H + r₂ • (Aᵀ * A))
      have h1 : penaltyPath H A r₁ ≤ x ⬝ᵥ ((H + r₁ • (Aᵀ * A)) *ᵥ x) := by
        rw [penaltyPath_def]
        exact Matrix.minEigenvalue_le_dotProduct _ hx
      have hdiff : x ⬝ᵥ ((H + r₁ • (Aᵀ * A)) *ᵥ x) - penaltyPath H A r₂ =
          (r₁ - r₂) * (x ⬝ᵥ ((Aᵀ * A) *ᵥ x)) := by
        rw [penaltyPath_def, ← hx_eq]
        simp only [add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
        ring
      have hnn := dotProduct_transpose_mul_self_nonneg A x
      calc
        penaltyPath H A r₁ - penaltyPath H A r₂
            ≤ x ⬝ᵥ ((H + r₁ • (Aᵀ * A)) *ᵥ x) - penaltyPath H A r₂ := sub_le_sub_right h1 _
        _ = (r₁ - r₂) * (x ⬝ᵥ ((Aᵀ * A) *ᵥ x)) := hdiff
        _ ≤ |r₁ - r₂| * (x ⬝ᵥ ((Aᵀ * A) *ᵥ x)) :=
            mul_le_mul_of_nonneg_right (le_abs_self _) hnn
        _ ≤ |r₁ - r₂| * Matrix.spectralNorm (Aᵀ * A) :=
            mul_le_mul_of_nonneg_left (hquad_le x hx) (abs_nonneg _)
        _ = Matrix.spectralNorm (Aᵀ * A) * |r₁ - r₂| := mul_comm _ _
    have h21 : penaltyPath H A ρ₂ - penaltyPath H A ρ₁ ≤
        Matrix.spectralNorm (Aᵀ * A) * |ρ₁ - ρ₂| := by
      simpa only [abs_sub_comm ρ₂ ρ₁] using hhalf ρ₂ ρ₁
    exact abs_le.mpr ⟨by linarith [h21], hhalf ρ₁ ρ₂⟩

/-- Global upper bound `f(ρ) ≤ λ_*` along the entire penalty path. -/
theorem penaltyPath_le_minEigenvalue (hmn : m < n) (H : Matrix (Fin n) (Fin n) ℝ)
    {A : Matrix (Fin m) (Fin n) ℝ} {Z : Matrix (Fin n) (Fin (n - m)) ℝ}
    (hZ : IsOrthoBasis Z (LinearMap.ker A.mulVecLin)) (ρ : ℝ) :
    penaltyPath H A ρ ≤ Matrix.minEigenvalue (Zᵀ * H * Z) := by
  have : NeZero (n - m) := ⟨Nat.sub_ne_zero_of_lt hmn⟩
  obtain ⟨w, hw, hw_eq⟩ := Matrix.exists_unit_dotProduct_eq_minEigenvalue (Zᵀ * H * Z)
  let x : Fin n → ℝ := Z *ᵥ w
  have hx_unit : x ⬝ᵥ x = 1 := by
    calc
      x ⬝ᵥ x = w ⬝ᵥ ((Zᵀ * Z) *ᵥ w) := mulVec_dotProduct_mulVec_one Z Z w w
      _ = w ⬝ᵥ w := by rw [hZ.transpose_mul_self, one_mulVec]
      _ = 1 := hw
  have hx_ker : A *ᵥ x = 0 := by
    have hmem : x ∈ LinearMap.range Z.mulVecLin := ⟨w, rfl⟩
    rw [hZ.2] at hmem
    exact hmem
  have hx_AtA : (Aᵀ * A) *ᵥ x = 0 := by rw [← mulVec_mulVec, hx_ker, mulVec_zero]
  rw [penaltyPath_def, ← hw_eq]
  refine (Matrix.minEigenvalue_le_dotProduct (H + ρ • (Aᵀ * A)) hx_unit).trans_eq ?_
  rw [add_mulVec, smul_mulVec, hx_AtA, smul_zero, add_zero]
  exact mulVec_dotProduct_mulVec Z H Z w w

/-- **Basic Spectral Properties of the Penalty Function (`lem:spectral_bounds`)**:
`f(ρ) = λ_min(H + ρ Aᵀ A)` is globally Lipschitz continuous, concave, and nondecreasing on `ℝ`, and
bounded above by `λ_* = λ_min(Zᵀ H Z)`. -/
theorem lem_spectral_bounds (hmn : m < n) (H : Matrix (Fin n) (Fin n) ℝ)
    {A : Matrix (Fin m) (Fin n) ℝ} {Z : Matrix (Fin n) (Fin (n - m)) ℝ}
    (hZ : IsOrthoBasis Z (LinearMap.ker A.mulVecLin)) :
    LipschitzWith (Real.toNNReal (Matrix.spectralNorm (Aᵀ * A))) (penaltyPath H A) ∧
      ConcaveOn ℝ Set.univ (penaltyPath H A) ∧
      Monotone (penaltyPath H A) ∧
      ∀ ρ : ℝ, penaltyPath H A ρ ≤ Matrix.minEigenvalue (Zᵀ * H * Z) :=
  ⟨penaltyPath_lipschitz H A,
   penaltyPath_concave H A,
   penaltyPath_monotone H A,
   penaltyPath_le_minEigenvalue hmn H hZ⟩

end SpectralBounds

/-! ### 5. Schur Complement Positive-Semidefinite Criterion (`lem:schur_psd_criterion`) -/

section SchurPSDCriterion

/-- **Schur Complement and Positive-Semidefinite Criterion (`lem:schur_psd_criterion`)**:
for `S ≻ 0`, `[[P, Y], [Yᵀ, S]] ⪰ 0` if and only if `P - Y S⁻¹ Yᵀ ⪰ 0`. -/
theorem lem_schur_psd_criterion {m n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    {Y : Matrix (Fin n) (Fin m) ℝ} {S : Matrix (Fin m) (Fin m) ℝ} (hS : S.PosDef) :
    (Matrix.fromBlocks P Y Yᵀ S).PosSemidef ↔ (P - Y * S⁻¹ * Yᵀ).PosSemidef := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.PosSemidef.fromBlocks_iff_of_posDef₂₂ P Y hS

end SchurPSDCriterion

end Papers.arxiv_2609_18538
