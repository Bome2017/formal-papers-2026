module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Shakouri, Henk J. van Waarde, M. Kanat
   Camlibel, "Experiment Design for Set-membership Identification: From Prior Knowledge to
   Universal Inputs", arXiv:2607.00844 (v1), https://arxiv.org/abs/2607.00844. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.MatrixSLemma
public import Papers.arxiv_2607_00844.SingularValueTools

import PaperLib.Analysis.Matrix.HermitianInverse
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# QMI Set Inclusions, Chebyshev Radius Formula, and Signal-to-Noise Bounds (`arXiv:2607.00844v1`)

This module formalizes Appendix Section F (`appendix.tex:225-430`) and Lemma 1
(`lem:noisy_rad_lower`, `UED_noisy.tex:40-47`):

- **QMI-induced sets and Schur complements (`qmiSet`, `qmiSchur`, `qmiCenter`)**:
  Chebyshev radius and center formula `lem:radcent_qmi` (`\rad \mathcal{Z}_p(N) =
  \sqrt{\sigma_1(N|N_{22}) / \sigma_p(N_{22})}` and `-N_{22}^{-1} N_{12}^\top \in \cent`).
- **Inner and outer QMI representations (`lem:exp_qmi`)**:
  `NIn` (`N_in`) and `NOut` (`N_out`) bounding `consistentSystems` from inside and outside.
- **Noisy consistency radius bounds (`lem:noisy_rad_lower`)**:
  - `(a)` `consistentSystems_isBounded_iff_sigmaD_pos` (direct rank-deficiency unboundedness when
    `σ_D = 0`, and upper bound `rad Σ_D ≤ √T · ε / σ_D` via `N_out` when `σ_D > 0`);
  - `(b)` `exists_restrictedBehavior_unbounded_or_sysChebRadius_ge` (noiseless data trajectory
    achieving either unbounded `Σ_D` or `rad Σ_D ≥ ε / σ_D` via `N_in`).

## Main declarations

- `Papers.«arxiv-2607.00844».qmiSet`, `Papers.«arxiv-2607.00844».qmiSchur`,
  `Papers.«arxiv-2607.00844».qmiCenter`.
- `Papers.«arxiv-2607.00844».qmiCenter_mem_qmiSet`,
  `Papers.«arxiv-2607.00844».spectralNorm_qmiCenter_sub_le_of_mem_qmiSet`,
  `Papers.«arxiv-2607.00844».qmiSet_chebRadius_eq`,
  `Papers.«arxiv-2607.00844».qmiSet_chebERadius_eq`,
  `Papers.«arxiv-2607.00844».qmiCenter_mem_chebCenters`,
  `Papers.«arxiv-2607.00844».qmiCenter_mem_intrinsicChebCenters`.
- `Papers.«arxiv-2607.00844».NIn`, `Papers.«arxiv-2607.00844».NOut`,
  `Papers.«arxiv-2607.00844».mem_consistentSystems_of_transpose_mem_qmiSet_NIn`,
  `Papers.«arxiv-2607.00844».transpose_mem_qmiSet_NOut_of_mem_consistentSystems`.
- `Papers.«arxiv-2607.00844».consistentSystems_isBounded_iff_sigmaD_pos`,
  `Papers.«arxiv-2607.00844».consistentSystems_sysChebRadius_le`,
  `Papers.«arxiv-2607.00844».exists_restrictedBehavior_unbounded_or_sysChebRadius_ge`.

## Source correspondence

- `appendix.tex` (`\label{lem:exp_qmi}`, `\label{eq:N_in}`, `\label{eq:N_out}`):
  `NIn`, `NOut`, and `lem:exp_qmi` inclusions (`appendix.tex:256-382`).
- `appendix.tex` (`\label{lem:radcent_qmi}`): `qmiSet_chebRadius_eq`, `qmiSet_chebERadius_eq`,
  `qmiCenter_mem_chebCenters`, and `qmiCenter_mem_intrinsicChebCenters` (`appendix.tex:384-387`).
- `UED_noisy.tex` (`\label{lem:noisy_rad_lower}`, `\label{lem:noisy_rad_lower(a)}`,
  `\label{lem:noisy_rad_lower(b)}`): `consistentSystems_isBounded_iff_sigmaD_pos`,
  `consistentSystems_sysChebRadius_le`, `exists_restrictedBehavior_unbounded_or_sysChebRadius_ge`
  (`UED_noisy.tex:40-47`, `appendix.tex:389-430`).

## Formalization notes

None (in `lem:noisy_rad_lower(a)`, the `σ_D = 0 → unbounded` direction is proved directly on
`consistentSystems`, avoiding the paper's `Z(N_in)` nonemptiness oversight noted in
`Errata.lean` / `README.md#formalization-notes`).
-/

public section

open scoped InnerProductSpace Matrix MatrixOrder Matrix.Norms.L2Operator ENNReal

namespace Papers.arxiv_2607_00844

section PrivateHelpers

private lemma dotProduct_mul_transpose_self {p r : Type*} [Fintype p] [Fintype r]
    (W : Matrix p r ℝ) (y : p → ℝ) :
    y ⬝ᵥ (W * Wᵀ) *ᵥ y = ∑ t : r, (y ⬝ᵥ fun i ↦ W i t) ^ 2 := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
  simp only [dotProduct, Matrix.vecMul, sq]

private lemma posSemidef_mul_transpose_self {p r : Type*} [Finite p] [Fintype r]
    (W : Matrix p r ℝ) : (W * Wᵀ).PosSemidef := by
  have := Fintype.ofFinite p
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun y ↦ ?_
  · rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.transpose_mul,
      Matrix.transpose_transpose]
  · rw [star_trivial, dotProduct_mul_transpose_self]
    exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private lemma posDef_mul_transpose_self_of_rank_eq {p r : Type*} [Fintype p] [Fintype r]
    {M : Matrix p r ℝ} (hM : M.rank = Fintype.card p) :
    (M * Mᵀ).PosDef := by
  classical
  have hinj : Function.Injective M.vecMul := (Matrix.rank_eq_card_iff_vecMul_injective M).mp hM
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (posSemidef_mul_transpose_self M).isHermitian
    fun y hy ↦ ?_
  rw [star_trivial, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
  have hne : M.vecMul y ≠ 0 := fun h0 ↦ hy (hinj (h0.trans (Matrix.zero_vecMul M).symm))
  obtain ⟨t₀, ht₀⟩ := Function.ne_iff.mp hne
  exact Finset.sum_pos' (fun t _ ↦ mul_self_nonneg _)
    ⟨t₀, Finset.mem_univ t₀, mul_self_pos.mpr ht₀⟩

private lemma singularValue_neg_eq {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (k : ℕ) : (-A).singularValue k = A.singularValue k := by
  rw [Matrix.singularValue_def, Matrix.singularValue_def,
    show (-A).toEuclideanLin = (-1 : ℝ) • A.toEuclideanLin from LinearMap.ext fun x ↦ by simp,
    LinearMap.singularValues_smul]
  simp

private lemma posDef_minEigenvalue_eq_singularValue {p : Type*} [Fintype p] [DecidableEq p]
    [Nonempty p] {P : Matrix p p ℝ} (hP : P.PosDef) :
    hP.isHermitian.minEigenvalue = P.singularValue (Fintype.card p - 1) := by
  have hmin_pos : 0 < hP.isHermitian.minEigenvalue := hP.minEigenvalue_pos
  have hupper : P.singularValue (Fintype.card p - 1) ≤ hP.isHermitian.minEigenvalue := by
    have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hP.isHermitian
    let b := hT.eigenvectorBasis finrank_euclideanSpace
    let ilast : Fin (Fintype.card p) :=
      ⟨Fintype.card p - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    let u : EuclideanSpace ℝ p := b ilast
    have hu_norm : ‖u‖ = 1 := b.orthonormal.norm_eq_one ilast
    have hu_apply : P.toEuclideanLin u = hP.isHermitian.minEigenvalue • u := by
      have heig := hT.apply_eigenvectorBasis finrank_euclideanSpace ilast
      change P.toEuclideanLin u = (hP.isHermitian.eigenvalues₀ ilast) • u at heig
      rwa [← hP.isHermitian.minEigenvalue_eq_eigenvalues₀_last] at heig
    have h1 : P.minSingularValue * ‖u‖ ≤ ‖P.toEuclideanLin u‖ :=
      Matrix.minSingularValue_mul_norm_le P u
    rw [minSingularValue_eq_singularValue, hu_norm, mul_one, hu_apply, norm_smul, hu_norm,
      mul_one, Real.norm_eq_abs, abs_of_pos hmin_pos] at h1
    exact h1
  have hlower : hP.isHermitian.minEigenvalue ≤ P.singularValue (Fintype.card p - 1) := by
    have hi : Fintype.card p - 1 < Module.finrank ℝ (EuclideanSpace ℝ p) := by
      rw [finrank_euclideanSpace]
      exact Nat.sub_lt Fintype.card_pos Nat.one_pos
    let i₀ : Fin (Module.finrank ℝ (EuclideanSpace ℝ p)) := ⟨Fintype.card p - 1, hi⟩
    let v : EuclideanSpace ℝ p := P.toEuclideanLin.rightSingularBasis i₀
    have hv_norm : ‖v‖ = 1 := P.toEuclideanLin.rightSingularBasis.orthonormal.norm_eq_one i₀
    have hv_apply : ‖P.toEuclideanLin v‖ = P.singularValue (Fintype.card p - 1) := by
      rw [Matrix.singularValue_def]
      exact P.toEuclideanLin.norm_apply_rightSingularBasis i₀
    have hq := hP.isHermitian.minEigenvalue_mul_norm_sq_le_re_inner v
    have hcs : ⟪v, P.toEuclideanLin v⟫_ℝ ≤ ‖v‖ * ‖P.toEuclideanLin v‖ :=
      real_inner_le_norm v (P.toEuclideanLin v)
    rw [RCLike.re_to_real, hv_norm, one_pow, mul_one] at hq
    rw [hv_norm, one_mul, hv_apply] at hcs
    exact hq.trans hcs
  exact le_antisymm hlower hupper

private lemma singularValue_mul_transpose_self_eq_sq {p r : Type*} [Fintype p] [Fintype r]
    [DecidableEq p] [DecidableEq r] [Nonempty p] {M : Matrix p r ℝ}
    (hM : M.rank = Fintype.card p) :
    (M * Mᵀ).singularValue (Fintype.card p - 1) =
      M.singularValue (Fintype.card p - 1) ^ 2 := by
  let P : Matrix p p ℝ := M * Mᵀ
  have hP : P.PosDef := posDef_mul_transpose_self_of_rank_eq hM
  rw [← posDef_minEigenvalue_eq_singularValue hP]
  have hP_eig_le : hP.isHermitian.minEigenvalue ≤ M.singularValue (Fintype.card p - 1) ^ 2 := by
    have hi : Fintype.card p - 1 < Module.finrank ℝ (EuclideanSpace ℝ p) := by
      rw [finrank_euclideanSpace]
      exact Nat.sub_lt Fintype.card_pos Nat.one_pos
    let i₀ : Fin (Module.finrank ℝ (EuclideanSpace ℝ p)) := ⟨Fintype.card p - 1, hi⟩
    let v : EuclideanSpace ℝ p := Mᵀ.toEuclideanLin.rightSingularBasis i₀
    have hv_norm : ‖v‖ = 1 := Mᵀ.toEuclideanLin.rightSingularBasis.orthonormal.norm_eq_one i₀
    have hv_apply : ‖Mᵀ.toEuclideanLin v‖ = M.singularValue (Fintype.card p - 1) := by
      have hn := Mᵀ.toEuclideanLin.norm_apply_rightSingularBasis i₀
      rw [← Matrix.singularValue_transpose M, Matrix.singularValue_def]
      exact hn
    have hinner : ⟪v, P.toEuclideanLin v⟫_ℝ = ‖Mᵀ.toEuclideanLin v‖ ^ 2 := by
      symm
      rw [← real_inner_self_eq_norm_sq, show Mᵀ = Mᴴ by ext i j; simp,
        Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]
      congr 1
      ext i
      change (M.toEuclideanLin ((LinearMap.adjoint M.toEuclideanLin) v)).ofLp i = (P *ᵥ v.ofLp) i
      rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
      have hMH : Mᴴ = Mᵀ := by ext a b; simp
      change (M *ᵥ (Mᴴ *ᵥ v.ofLp)) i = (P *ᵥ v.ofLp) i
      rw [hMH, Matrix.mulVec_mulVec]
    have hq := hP.isHermitian.minEigenvalue_mul_norm_sq_le_re_inner v
    rw [RCLike.re_to_real, hv_norm, one_pow, mul_one, hinner, hv_apply] at hq
    exact hq
  have hM_le_eig : M.singularValue (Fintype.card p - 1) ^ 2 ≤ hP.isHermitian.minEigenvalue := by
    have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hP.isHermitian
    let b := hT.eigenvectorBasis finrank_euclideanSpace
    let ilast : Fin (Fintype.card p) :=
      ⟨Fintype.card p - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    let u : EuclideanSpace ℝ p := b ilast
    have hu_norm : ‖u‖ = 1 := b.orthonormal.norm_eq_one ilast
    have hu_apply : P.toEuclideanLin u = hP.isHermitian.minEigenvalue • u := by
      have heig := hT.apply_eigenvectorBasis finrank_euclideanSpace ilast
      change P.toEuclideanLin u = (hP.isHermitian.eigenvalues₀ ilast) • u at heig
      rwa [← hP.isHermitian.minEigenvalue_eq_eigenvalues₀_last] at heig
    have hinner : ⟪u, P.toEuclideanLin u⟫_ℝ = ‖Mᵀ.toEuclideanLin u‖ ^ 2 := by
      symm
      rw [← real_inner_self_eq_norm_sq, show Mᵀ = Mᴴ by ext i j; simp,
        Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]
      congr 1
      ext i
      change (M.toEuclideanLin ((LinearMap.adjoint M.toEuclideanLin) u)).ofLp i = (P *ᵥ u.ofLp) i
      rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
      have hMH : Mᴴ = Mᵀ := by ext a b; simp
      change (M *ᵥ (Mᴴ *ᵥ u.ofLp)) i = (P *ᵥ u.ofLp) i
      rw [hMH, Matrix.mulVec_mulVec]
    have h1 : Mᵀ.minSingularValue * ‖u‖ ≤ ‖Mᵀ.toEuclideanLin u‖ :=
      Matrix.minSingularValue_mul_norm_le Mᵀ u
    rw [hu_norm, mul_one, minSingularValue_eq_singularValue, Matrix.singularValue_transpose] at h1
    have hsq : M.singularValue (Fintype.card p - 1) ^ 2 ≤ ‖Mᵀ.toEuclideanLin u‖ ^ 2 :=
      pow_le_pow_left₀ (Matrix.singularValue_nonneg _ _) h1 2
    rw [← hinner, hu_apply, inner_smul_right, real_inner_self_eq_norm_sq, hu_norm, one_pow,
      mul_one] at hsq
    exact hsq
  exact le_antisymm hP_eig_le hM_le_eig

private lemma posSemidef_exists_unit_eigenvector_spectralNorm {q : Type*} [Fintype q]
    [DecidableEq q] [Nonempty q] {Q : Matrix q q ℝ} (hQ : Q.PosSemidef) :
    ∃ v : q → ℝ, v ⬝ᵥ v = 1 ∧ Q *ᵥ v = Matrix.spectralNorm Q • v := by
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hQ.isHermitian
  let b := hT.eigenvectorBasis finrank_euclideanSpace
  let i0 : Fin (Fintype.card q) := ⟨0, Fintype.card_pos⟩
  let vE : EuclideanSpace ℝ q := b i0
  have hv_norm : ‖vE‖ = 1 := b.orthonormal.norm_eq_one i0
  have hv_eig : Q.toEuclideanLin vE = Matrix.spectralNorm Q • vE := by
    have heig := hT.apply_eigenvectorBasis finrank_euclideanSpace i0
    change Q.toEuclideanLin vE = (hQ.isHermitian.eigenvalues₀ i0) • vE at heig
    rwa [← hQ.l2_opNorm_eq_eigenvalues₀_zero, ← Matrix.spectralNorm_eq_l2OpNorm] at heig
  refine ⟨vE.ofLp, ?_, ?_⟩
  · have hnsq : ‖vE‖ ^ 2 = vE.ofLp ⬝ᵥ vE.ofLp := by
      rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq]
    rw [← hnsq, hv_norm, one_pow]
  · ext i
    exact congrArg (fun z : EuclideanSpace ℝ q ↦ z.ofLp i) hv_eig

private lemma posDef_exists_unit_eigenvector_minEigenvalue {p : Type*} [Fintype p]
    [DecidableEq p] [Nonempty p] {P : Matrix p p ℝ} (hP : P.PosDef) :
    ∃ u : p → ℝ, u ⬝ᵥ u = 1 ∧ P *ᵥ u = hP.isHermitian.minEigenvalue • u := by
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hP.isHermitian
  let b := hT.eigenvectorBasis finrank_euclideanSpace
  let ilast : Fin (Fintype.card p) :=
    ⟨Fintype.card p - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  let uE : EuclideanSpace ℝ p := b ilast
  have hu_norm : ‖uE‖ = 1 := b.orthonormal.norm_eq_one ilast
  have hu_eig : P.toEuclideanLin uE = hP.isHermitian.minEigenvalue • uE := by
    have heig := hT.apply_eigenvectorBasis finrank_euclideanSpace ilast
    change P.toEuclideanLin uE = (hP.isHermitian.eigenvalues₀ ilast) • uE at heig
    rwa [← hP.isHermitian.minEigenvalue_eq_eigenvalues₀_last] at heig
  refine ⟨uE.ofLp, ?_, ?_⟩
  · have hnsq : ‖uE‖ ^ 2 = uE.ofLp ⬝ᵥ uE.ofLp := by
      rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq]
    rw [← hnsq, hu_norm, one_pow]
  · ext i
    exact congrArg (fun z : EuclideanSpace ℝ p ↦ z.ofLp i) hu_eig

private lemma chebRadius_transpose_image {p q : Type*} [Fintype p] [Fintype q]
    [DecidableEq p] [DecidableEq q] (X : Set (Matrix p q ℝ)) :
    chebRadius (Matrix.transpose '' X) = chebRadius X := by
  rw [chebRadius_def, chebRadius_def, Metric.seminormChebyshevRadius_def,
    Metric.seminormChebyshevRadius_def]
  congr 1
  ext r
  simp only [Set.mem_image, Set.mem_univ, true_and]
  constructor
  · rintro ⟨C, rfl⟩
    refine ⟨Cᵀ, ?_⟩
    rw [Metric.seminormEccentricity_def, Metric.seminormEccentricity_def]
    congr 1
    ext s
    simp only [Set.mem_image, spectralNormSeminorm_apply]
    constructor
    · rintro ⟨Y, hY, rfl⟩
      refine ⟨Yᵀ, Set.mem_image_of_mem _ hY, ?_⟩
      rw [← Matrix.spectralNorm_transpose (C - Yᵀ), Matrix.transpose_sub,
        Matrix.transpose_transpose]
    · rintro ⟨_, ⟨Y, hY, rfl⟩, rfl⟩
      refine ⟨Y, hY, ?_⟩
      rw [← Matrix.spectralNorm_transpose (Cᵀ - Y), Matrix.transpose_sub,
        Matrix.transpose_transpose]
  · rintro ⟨C, rfl⟩
    refine ⟨Cᵀ, ?_⟩
    rw [Metric.seminormEccentricity_def, Metric.seminormEccentricity_def]
    congr 1
    ext s
    simp only [Set.mem_image, spectralNormSeminorm_apply]
    constructor
    · rintro ⟨_, ⟨Y, hY, rfl⟩, rfl⟩
      refine ⟨Y, hY, ?_⟩
      rw [← Matrix.spectralNorm_transpose (Cᵀ - Yᵀ), Matrix.transpose_sub,
        Matrix.transpose_transpose, Matrix.transpose_transpose]
    · rintro ⟨Y, hY, rfl⟩
      refine ⟨Yᵀ, Set.mem_image_of_mem _ hY, ?_⟩
      rw [← Matrix.spectralNorm_transpose (Cᵀ - Yᵀ), Matrix.transpose_sub,
        Matrix.transpose_transpose, Matrix.transpose_transpose]

private lemma chebERadius_transpose_image {p q : Type*} [Fintype p] [Fintype q]
    [DecidableEq p] [DecidableEq q] (X : Set (Matrix p q ℝ)) :
    chebERadius (Matrix.transpose '' X) = chebERadius X := by
  rw [chebERadius_def, chebERadius_def]
  refine le_antisymm ?_ ?_
  · refine le_iInf fun C ↦ ?_
    refine (iInf_le _ Cᵀ).trans ?_
    refine iSup₂_le fun Z hZ ↦ ?_
    rcases hZ with ⟨Y, hY, rfl⟩
    rw [← Matrix.spectralNorm_transpose (Cᵀ - Yᵀ), Matrix.transpose_sub,
      Matrix.transpose_transpose, Matrix.transpose_transpose]
    exact le_biSup (fun W ↦ ENNReal.ofReal (Matrix.spectralNorm (C - W))) hY
  · refine le_iInf fun C ↦ ?_
    refine (iInf_le _ Cᵀ).trans ?_
    refine iSup₂_le fun Y hY ↦ ?_
    have hmem : Yᵀ ∈ Matrix.transpose '' X := Set.mem_image_of_mem _ hY
    rw [← Matrix.spectralNorm_transpose (Cᵀ - Y), Matrix.transpose_sub,
      Matrix.transpose_transpose]
    exact le_biSup (fun W ↦ ENNReal.ofReal (Matrix.spectralNorm (C - W))) hmem

private lemma spectralNorm_smul_one_eq {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (c : ℝ) : Matrix.spectralNorm (c • (1 : Matrix n n ℝ)) = |c| := by
  obtain ⟨i₀⟩ := ‹Nonempty n›
  have h1 : Matrix.spectralNorm (1 : Matrix n n ℝ) = 1 := by
    refine le_antisymm ((spectralNorm_le_iff_euclidNorm zero_le_one).mpr fun v ↦ by simp) ?_
    let v : n → ℝ := fun i ↦ if i = i₀ then 1 else 0
    have hv : euclidNorm v = 1 := by simp [euclidNorm_def, v, dotProduct]
    have h := euclidNorm_mulVec_le (1 : Matrix n n ℝ) v
    rwa [Matrix.one_mulVec, hv, mul_one] at h
  rw [Matrix.spectralNorm_smul, h1, mul_one]

end PrivateHelpers

/-! ### 1. QMI-Induced Sets and Chebyshev Radius/Center Formula (`lem:radcent_qmi`) -/

section QMIChebyshev

/-- QMI-induced set `Z_p(N) = {Z ∈ ℝ^{p × q} | [I_q, Zᵀ] N [I_q, Zᵀ]ᵀ ≥ 0}`
(`appendix.tex:238`). -/
def qmiSet {q p : Type*} [Fintype q] [Fintype p] [DecidableEq q]
    (N : Matrix (q ⊕ p) (q ⊕ p) ℝ) : Set (Matrix p q ℝ) :=
  {Z | (Matrix.quadMatForm N Z).PosSemidef}

theorem qmiSet_def {q p : Type*} [Fintype q] [Fintype p] [DecidableEq q]
    (N : Matrix (q ⊕ p) (q ⊕ p) ℝ) :
    qmiSet N = {Z | (Matrix.quadMatForm N Z).PosSemidef} := by rfl

@[simp] theorem mem_qmiSet_iff {q p : Type*} [Fintype q] [Fintype p] [DecidableEq q]
    {N : Matrix (q ⊕ p) (q ⊕ p) ℝ} {Z : Matrix p q ℝ} :
    Z ∈ qmiSet N ↔ (Matrix.quadMatForm N Z).PosSemidef := Iff.rfl

/-- Generalized Schur complement `N | N₂₂ = N₁₁ - N₁₂ N₂₂⁻¹ N₂₁` for symmetric `N` with
`N₂₂ < 0` (`appendix.tex:236`). -/
noncomputable def qmiSchur {q p : Type*} [Fintype p] [DecidableEq p]
    (N : Matrix (q ⊕ p) (q ⊕ p) ℝ) : Matrix q q ℝ :=
  N.toBlocks₁₁ + N.toBlocks₁₂ * (-N.toBlocks₂₂)⁻¹ * N.toBlocks₁₂ᵀ

theorem qmiSchur_def {q p : Type*} [Fintype p] [DecidableEq p]
    (N : Matrix (q ⊕ p) (q ⊕ p) ℝ) :
    qmiSchur N = N.toBlocks₁₁ + N.toBlocks₁₂ * (-N.toBlocks₂₂)⁻¹ * N.toBlocks₁₂ᵀ := by rfl

/-- Chebyshev center candidate `Z_c = -N₂₂⁻¹ N₁₂ᵀ` (`appendix.tex:386`). -/
noncomputable def qmiCenter {q p : Type*} [Fintype p] [DecidableEq p]
    (N : Matrix (q ⊕ p) (q ⊕ p) ℝ) : Matrix p q ℝ :=
  (-N.toBlocks₂₂)⁻¹ * N.toBlocks₁₂ᵀ

theorem qmiCenter_def {q p : Type*} [Fintype p] [DecidableEq p]
    (N : Matrix (q ⊕ p) (q ⊕ p) ℝ) :
    qmiCenter N = (-N.toBlocks₂₂)⁻¹ * N.toBlocks₁₂ᵀ := by rfl

lemma qmiSchur_isSymm {q p : Type*} [Fintype p] [DecidableEq p]
    {N : Matrix (q ⊕ p) (q ⊕ p) ℝ} (hN : N.IsSymm) (hP₂ : (-N.toBlocks₂₂).PosDef) :
    (qmiSchur N).IsSymm := by
  have h11 : N.toBlocks₁₁.IsSymm := by
    ext i j; simpa [Matrix.toBlocks₁₁] using hN.apply (Sum.inl i) (Sum.inl j)
  have hPinv : (-N.toBlocks₂₂)⁻¹.IsSymm :=
    Matrix.isHermitian_iff_isSymm.mp hP₂.inv.isHermitian
  rw [qmiSchur_def, Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_transpose, h11.eq, hPinv.eq, Matrix.mul_assoc]

/-- When `N | N₂₂ ≥ 0`, the center candidate `qmiCenter N` belongs to `qmiSet N`. -/
theorem qmiCenter_mem_qmiSet {q p : Type*} [Fintype q] [Fintype p] [DecidableEq q] [DecidableEq p]
    {N : Matrix (q ⊕ p) (q ⊕ p) ℝ} (hN : N.IsSymm) (hP₂ : (-N.toBlocks₂₂).PosDef)
    (hQ : (qmiSchur N).PosSemidef) :
    qmiCenter N ∈ qmiSet N := by
  rw [mem_qmiSet_iff, Matrix.quadMatForm_eq_schur_sub hN hP₂ (qmiCenter N)]
  simpa [qmiCenter_def, qmiSchur_def] using hQ

/-- Radius upper bound for every element of `qmiSet N` (`appendix.tex:386`). -/
theorem spectralNorm_qmiCenter_sub_le_of_mem_qmiSet {q p : Type*} [Fintype q] [Fintype p]
    [DecidableEq q] [DecidableEq p] [Nonempty p]
    {N : Matrix (q ⊕ p) (q ⊕ p) ℝ} (hN : N.IsSymm) (hP₂ : (-N.toBlocks₂₂).PosDef)
    {Z : Matrix p q ℝ} (hZ : Z ∈ qmiSet N) :
    Matrix.spectralNorm (qmiCenter N - Z) ≤
      Real.sqrt (Matrix.spectralNorm (qmiSchur N) /
        N.toBlocks₂₂.singularValue (Fintype.card p - 1)) := by
  let P₂ := -N.toBlocks₂₂
  let Q := qmiSchur N
  have hP₂_sing : P₂.singularValue (Fintype.card p - 1) =
      N.toBlocks₂₂.singularValue (Fintype.card p - 1) :=
    singularValue_neg_eq N.toBlocks₂₂ (Fintype.card p - 1)
  have hmin_eq : hP₂.isHermitian.minEigenvalue = N.toBlocks₂₂.singularValue (Fintype.card p - 1) :=
    (posDef_minEigenvalue_eq_singularValue hP₂).trans hP₂_sing
  have hmin_pos : 0 < hP₂.isHermitian.minEigenvalue := hP₂.minEigenvalue_pos
  have hschur := Matrix.quadMatForm_eq_schur_sub hN hP₂ Z
  change Matrix.quadMatForm N Z = Q - (Z - qmiCenter N)ᵀ * P₂ * (Z - qmiCenter N) at hschur
  have hdiff_eq : (Z - qmiCenter N)ᵀ * P₂ * (Z - qmiCenter N) =
      Q - Matrix.quadMatForm N Z := by
    rw [hschur]; abel
  rw [← Matrix.spectralNorm_neg, neg_sub]
  refine (spectralNorm_le_iff_euclidNorm (Real.sqrt_nonneg _)).mpr fun x ↦ ?_
  have hlow : hP₂.isHermitian.minEigenvalue * euclidNorm ((Z - qmiCenter N) *ᵥ x) ^ 2 ≤
      ((Z - qmiCenter N) *ᵥ x) ⬝ᵥ P₂ *ᵥ ((Z - qmiCenter N) *ᵥ x) := by
    rw [euclidNorm_sq]
    exact hP₂.isHermitian.minEigenvalue_mul_dotProduct_le ((Z - qmiCenter N) *ᵥ x)
  have hquad : ((Z - qmiCenter N) *ᵥ x) ⬝ᵥ P₂ *ᵥ ((Z - qmiCenter N) *ᵥ x) =
      x ⬝ᵥ Q *ᵥ x - x ⬝ᵥ Matrix.quadMatForm N Z *ᵥ x := by
    calc ((Z - qmiCenter N) *ᵥ x) ⬝ᵥ P₂ *ᵥ ((Z - qmiCenter N) *ᵥ x)
        = (x ᵥ* (Z - qmiCenter N)ᵀ) ⬝ᵥ (P₂ *ᵥ ((Z - qmiCenter N) *ᵥ x)) := by
            rw [Matrix.vecMul_transpose]
      _ = x ⬝ᵥ ((Z - qmiCenter N)ᵀ *ᵥ (P₂ *ᵥ ((Z - qmiCenter N) *ᵥ x))) := by
            rw [← Matrix.dotProduct_mulVec]
      _ = x ⬝ᵥ (Q - Matrix.quadMatForm N Z) *ᵥ x := by
            rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hdiff_eq]
      _ = x ⬝ᵥ Q *ᵥ x - x ⬝ᵥ Matrix.quadMatForm N Z *ᵥ x := by
            rw [Matrix.sub_mulVec, dotProduct_sub]
  have hZnonneg : 0 ≤ x ⬝ᵥ Matrix.quadMatForm N Z *ᵥ x := by
    simpa only [star_trivial] using hZ.dotProduct_mulVec_nonneg x
  have hupp : x ⬝ᵥ Q *ᵥ x ≤ Matrix.spectralNorm Q * euclidNorm x ^ 2 := by
    calc x ⬝ᵥ Q *ᵥ x
        ≤ |x ⬝ᵥ Q *ᵥ x| := le_abs_self _
      _ ≤ euclidNorm x * euclidNorm (Q *ᵥ x) := abs_dotProduct_le_euclidNorm _ _
      _ ≤ euclidNorm x * (Matrix.spectralNorm Q * euclidNorm x) :=
          mul_le_mul_of_nonneg_left (euclidNorm_mulVec_le Q x) (euclidNorm_nonneg _)
      _ = Matrix.spectralNorm Q * euclidNorm x ^ 2 := by ring
  have hsq : euclidNorm ((Z - qmiCenter N) *ᵥ x) ^ 2 ≤
      (Matrix.spectralNorm Q / N.toBlocks₂₂.singularValue (Fintype.card p - 1)) *
        euclidNorm x ^ 2 := by
    rw [← hmin_eq, div_mul_eq_mul_div, le_div_iff₀ hmin_pos]
    linarith [hlow, hquad, hZnonneg, hupp]
  have hsing_nonneg : 0 ≤ N.toBlocks₂₂.singularValue (Fintype.card p - 1) :=
    hmin_eq ▸ hmin_pos.le
  rw [← Real.sqrt_sq (euclidNorm_nonneg ((Z - qmiCenter N) *ᵥ x)),
    ← Real.sqrt_sq (euclidNorm_nonneg x),
    ← Real.sqrt_mul (div_nonneg (Matrix.spectralNorm_nonneg _) hsing_nonneg)]
  exact Real.sqrt_le_sqrt hsq

private lemma qmiSet_exists_antipodal_witness {q p : Type*} [Fintype q] [Fintype p]
    [DecidableEq q] [DecidableEq p] [Nonempty q] [Nonempty p]
    {N : Matrix (q ⊕ p) (q ⊕ p) ℝ} (hN : N.IsSymm) (hP₂ : (-N.toBlocks₂₂).PosDef)
    (hQ : (qmiSchur N).PosSemidef) :
    let r := Real.sqrt (Matrix.spectralNorm (qmiSchur N) /
      N.toBlocks₂₂.singularValue (Fintype.card p - 1))
    ∃ δ : Matrix p q ℝ,
      Matrix.spectralNorm δ = r ∧ qmiCenter N + δ ∈ qmiSet N ∧ qmiCenter N - δ ∈ qmiSet N := by
  intro r
  let P₂ := -N.toBlocks₂₂
  let Q := qmiSchur N
  have hP₂_sing : P₂.singularValue (Fintype.card p - 1) =
      N.toBlocks₂₂.singularValue (Fintype.card p - 1) :=
    singularValue_neg_eq N.toBlocks₂₂ (Fintype.card p - 1)
  have hmin_eq : hP₂.isHermitian.minEigenvalue = N.toBlocks₂₂.singularValue (Fintype.card p - 1) :=
    (posDef_minEigenvalue_eq_singularValue hP₂).trans hP₂_sing
  have hmin_pos : 0 < hP₂.isHermitian.minEigenvalue := hP₂.minEigenvalue_pos
  have hQ_sym : Q.IsSymm := qmiSchur_isSymm hN hP₂
  obtain ⟨v, hv_dot, hv_eig⟩ := posSemidef_exists_unit_eigenvector_spectralNorm hQ
  obtain ⟨u, hu_dot, hu_eig⟩ := posDef_exists_unit_eigenvector_minEigenvalue hP₂
  have hv_norm : euclidNorm v = 1 := by simp [euclidNorm_def, hv_dot]
  have hu_norm : euclidNorm u = 1 := by simp [euclidNorm_def, hu_dot]
  let δ : Matrix p q ℝ := Matrix.of fun i j ↦ r * u i * v j
  have hδ_mulVec : ∀ x : q → ℝ, δ *ᵥ x = (r * (v ⬝ᵥ x)) • u := by
    intro x
    ext i
    simp only [δ, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hr_nonneg : 0 ≤ r := Real.sqrt_nonneg _
  have hr_sq : r ^ 2 = Matrix.spectralNorm Q / hP₂.isHermitian.minEigenvalue := by
    rw [hmin_eq]
    exact Real.sq_sqrt (div_nonneg (Matrix.spectralNorm_nonneg _) (hmin_eq ▸ hmin_pos.le))
  have hδ_norm : Matrix.spectralNorm δ = r := by
    refine le_antisymm ?_ ?_
    · refine (spectralNorm_le_iff_euclidNorm hr_nonneg).mpr fun x ↦ ?_
      rw [hδ_mulVec x, euclidNorm_smul, hu_norm, mul_one, abs_mul, abs_of_nonneg hr_nonneg]
      calc r * |v ⬝ᵥ x|
          ≤ r * (euclidNorm v * euclidNorm x) :=
            mul_le_mul_of_nonneg_left (abs_dotProduct_le_euclidNorm v x) hr_nonneg
        _ = r * euclidNorm x := by rw [hv_norm, one_mul]
    · have hle := euclidNorm_mulVec_le δ v
      rw [hδ_mulVec v, hv_dot, hv_norm, mul_one, mul_one, euclidNorm_smul, hu_norm, mul_one,
        abs_of_nonneg hr_nonneg] at hle
      exact hle
  have hpos_mem : ∀ s : ℝ, |s| = 1 → qmiCenter N + s • δ ∈ qmiSet N := by
    intro s hs
    rw [mem_qmiSet_iff, Matrix.quadMatForm_eq_schur_sub hN hP₂ (qmiCenter N + s • δ)]
    change (Q - (qmiCenter N + s • δ - qmiCenter N)ᵀ * P₂ *
      (qmiCenter N + s • δ - qmiCenter N)).PosSemidef
    rw [add_sub_cancel_left]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
    · have hsym1 : ((s • δ)ᵀ * P₂ * (s • δ)).IsSymm := by
        rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
          Matrix.transpose_transpose,
          (Matrix.isHermitian_iff_isSymm.mp hP₂.isHermitian).eq, Matrix.mul_assoc]
      exact Matrix.isHermitian_iff_isSymm.mpr (hQ_sym.sub hsym1)
    · rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub]
      have hterm : x ⬝ᵥ ((s • δ)ᵀ * P₂ * (s • δ)) *ᵥ x =
          Matrix.spectralNorm Q * (v ⬝ᵥ x) ^ 2 := by
        calc x ⬝ᵥ ((s • δ)ᵀ * P₂ * (s • δ)) *ᵥ x
            = (x ᵥ* (s • δ)ᵀ) ⬝ᵥ (P₂ *ᵥ ((s • δ) *ᵥ x)) := by
                rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
                  Matrix.vecMul_transpose]
          _ = ((s • δ) *ᵥ x) ⬝ᵥ (P₂ *ᵥ ((s • δ) *ᵥ x)) := by
                rw [Matrix.vecMul_transpose]
          _ = ((s * (r * (v ⬝ᵥ x))) • u) ⬝ᵥ (P₂ *ᵥ ((s * (r * (v ⬝ᵥ x))) • u)) := by
                rw [Matrix.smul_mulVec, hδ_mulVec x, smul_smul]
          _ = (s * (r * (v ⬝ᵥ x))) * ((s * (r * (v ⬝ᵥ x))) *
                hP₂.isHermitian.minEigenvalue * (u ⬝ᵥ u)) := by
                rw [Matrix.mulVec_smul, hu_eig, smul_dotProduct, dotProduct_smul, dotProduct_smul]
                simp only [smul_eq_mul]; ring
          _ = Matrix.spectralNorm Q * (v ⬝ᵥ x) ^ 2 := by
                have hs2 : s ^ 2 = 1 := (sq_abs s).symm.trans (by rw [hs, one_pow])
                rw [hu_dot, mul_one]
                calc (s * (r * (v ⬝ᵥ x))) * ((s * (r * (v ⬝ᵥ x))) * hP₂.isHermitian.minEigenvalue)
                    = s ^ 2 * r ^ 2 * hP₂.isHermitian.minEigenvalue * (v ⬝ᵥ x) ^ 2 := by ring
                  _ = Matrix.spectralNorm Q * (v ⬝ᵥ x) ^ 2 := by
                      rw [hs2, one_mul, hr_sq, div_mul_cancel₀ _ hmin_pos.ne']
      let w : q → ℝ := x - (v ⬝ᵥ x) • v
      have hwv : w ⬝ᵥ v = 0 := by
        simp [w, dotProduct_sub, dotProduct_smul, smul_eq_mul, hv_dot, dotProduct_comm]
      have hx_eq : x = w + (v ⬝ᵥ x) • v := by simp [w]
      have hQx : x ⬝ᵥ Q *ᵥ x = w ⬝ᵥ Q *ᵥ w + Matrix.spectralNorm Q * (v ⬝ᵥ x) ^ 2 := by
        have hv_eigQ : Q *ᵥ v = Matrix.spectralNorm Q • v := hv_eig
        conv_lhs => rw [hx_eq]
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, hv_eigQ]
        simp only [dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul]
        have hcross : v ⬝ᵥ Q *ᵥ w = 0 := by
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hQ_sym.eq, hv_eigQ,
            smul_dotProduct, smul_eq_mul, dotProduct_comm, hwv, mul_zero]
        rw [hcross, hv_dot, hwv]
        ring
      have hwnonneg : 0 ≤ w ⬝ᵥ Q *ᵥ w := by
        simpa only [star_trivial] using hQ.dotProduct_mulVec_nonneg w
      change 0 ≤ x ⬝ᵥ Q *ᵥ x - x ⬝ᵥ ((s • δ)ᵀ * P₂ * (s • δ)) *ᵥ x
      rw [hterm, hQx]
      linarith
  refine ⟨δ, hδ_norm, ?_, ?_⟩
  · simpa only [one_smul] using hpos_mem 1 (by simp)
  · simpa only [neg_one_smul, ← sub_eq_add_neg] using hpos_mem (-1) (by simp)

/-- Boundedness and exact Chebyshev radius `lem:radcent_qmi` (`appendix.tex:386`) for `qmiSet N`. -/
theorem qmiSet_chebRadius_eq {q p : Type*} [Fintype q] [Fintype p] [DecidableEq q] [DecidableEq p]
    [Nonempty q] [Nonempty p]
    {N : Matrix (q ⊕ p) (q ⊕ p) ℝ} (hN : N.IsSymm) (hP₂ : (-N.toBlocks₂₂).PosDef)
    (hQ : (qmiSchur N).PosSemidef) :
    Bornology.IsBounded (qmiSet N) ∧
      chebRadius (qmiSet N) =
        Real.sqrt (Matrix.spectralNorm (qmiSchur N) /
          N.toBlocks₂₂.singularValue (Fintype.card p - 1)) := by
  let r := Real.sqrt (Matrix.spectralNorm (qmiSchur N) /
    N.toBlocks₂₂.singularValue (Fintype.card p - 1))
  have hmem := qmiCenter_mem_qmiSet hN hP₂ hQ
  have hupp : ∀ Z ∈ qmiSet N, Matrix.spectralNorm (qmiCenter N - Z) ≤ r := fun Z hZ ↦
    spectralNorm_qmiCenter_sub_le_of_mem_qmiSet hN hP₂ hZ
  have hbdd : Bornology.IsBounded (qmiSet N) := by
    rw [isBounded_matrix_iff_spectralNorm]
    refine ⟨Matrix.spectralNorm (qmiCenter N) + r, fun Z hZ ↦ ?_⟩
    have hsub := hupp Z hZ
    have htri : Matrix.spectralNorm Z ≤
        Matrix.spectralNorm (qmiCenter N) + Matrix.spectralNorm (qmiCenter N - Z) := by
      conv_lhs => rw [show Z = qmiCenter N - (qmiCenter N - Z) by abel]
      exact Matrix.spectralNorm_sub_le _ _
    linarith
  refine ⟨hbdd, le_antisymm (chebRadius_le_of_forall ⟨qmiCenter N, hmem⟩ hupp) ?_⟩
  obtain ⟨δ, hδ_norm, hplus, hminus⟩ := qmiSet_exists_antipodal_witness hN hP₂ hQ
  have hE : chebERadius (qmiSet N) ≤ ENNReal.ofReal (chebRadius (qmiSet N)) :=
    (chebERadius_eq_ofReal_chebRadius ⟨qmiCenter N, hmem⟩ hbdd).le
  have hr_nonneg : 0 ≤ chebRadius (qmiSet N) := by
    rw [chebRadius_def]
    exact Metric.seminormChebyshevRadius_nonneg (spectralNormSeminorm p q) (qmiSet N)
  have h2r : 2 * r ≤ 2 * chebRadius (qmiSet N) := by
    have hdist := spectralNorm_sub_le_two_mul_of_chebERadius_le hr_nonneg hE hplus hminus
    have hdiff : (qmiCenter N + δ) - (qmiCenter N - δ) = (2 : ℝ) • δ := by
      ext i j; simp; ring
    rw [hdiff, Matrix.spectralNorm_smul, abs_of_pos two_pos, hδ_norm] at hdist
    exact hdist
  linarith

/-- Extended Chebyshev radius version of `lem:radcent_qmi`. -/
theorem qmiSet_chebERadius_eq {q p : Type*} [Fintype q] [Fintype p] [DecidableEq q] [DecidableEq p]
    [Nonempty q] [Nonempty p]
    {N : Matrix (q ⊕ p) (q ⊕ p) ℝ} (hN : N.IsSymm) (hP₂ : (-N.toBlocks₂₂).PosDef)
    (hQ : (qmiSchur N).PosSemidef) :
    chebERadius (qmiSet N) =
      ENNReal.ofReal (Real.sqrt (Matrix.spectralNorm (qmiSchur N) /
        N.toBlocks₂₂.singularValue (Fintype.card p - 1))) := by
  obtain ⟨hbdd, hrad⟩ := qmiSet_chebRadius_eq hN hP₂ hQ
  rw [chebERadius_eq_ofReal_chebRadius ⟨qmiCenter N, qmiCenter_mem_qmiSet hN hP₂ hQ⟩ hbdd, hrad]

/-- Chebyshev center membership `lem:radcent_qmi` (`appendix.tex:386`):
`-N₂₂⁻¹ N₁₂ᵀ ∈ cent Z_p(N)` (both ambient and intrinsic). -/
theorem qmiCenter_mem_chebCenters {q p : Type*} [Fintype q] [Fintype p] [DecidableEq q]
    [DecidableEq p] [Nonempty q] [Nonempty p]
    {N : Matrix (q ⊕ p) (q ⊕ p) ℝ} (hN : N.IsSymm) (hP₂ : (-N.toBlocks₂₂).PosDef)
    (hQ : (qmiSchur N).PosSemidef) :
    qmiCenter N ∈ chebCenters (qmiSet N) := by
  rw [mem_chebCenters_iff, (qmiSet_chebRadius_eq hN hP₂ hQ).2]
  intro Z hZ
  exact spectralNorm_qmiCenter_sub_le_of_mem_qmiSet hN hP₂ hZ

/-- Intrinsic Chebyshev center membership for `lem:radcent_qmi` (since `qmiCenter N ∈ qmiSet N`). -/
theorem qmiCenter_mem_intrinsicChebCenters {q p : Type*} [Fintype q] [Fintype p] [DecidableEq q]
    [DecidableEq p] [Nonempty q] [Nonempty p]
    {N : Matrix (q ⊕ p) (q ⊕ p) ℝ} (hN : N.IsSymm) (hP₂ : (-N.toBlocks₂₂).PosDef)
    (hQ : (qmiSchur N).PosSemidef) :
    qmiCenter N ∈ intrinsicChebCenters (qmiSet N) := by
  have hmem := qmiCenter_mem_qmiSet hN hP₂ hQ
  obtain ⟨hbdd, hrad⟩ := qmiSet_chebRadius_eq hN hP₂ hQ
  rw [mem_intrinsicChebCenters_iff]
  refine ⟨hmem, fun Z hZ ↦ ?_⟩
  have hupp : ∀ Y ∈ qmiSet N, Matrix.spectralNorm (qmiCenter N - Y) ≤
      Real.sqrt (Matrix.spectralNorm (qmiSchur N) /
        N.toBlocks₂₂.singularValue (Fintype.card p - 1)) := fun Y hY ↦
    spectralNorm_qmiCenter_sub_le_of_mem_qmiSet hN hP₂ hY
  have hrad_le_intr : chebRadius (qmiSet N) ≤ intrinsicChebRadius (qmiSet N) := by
    rw [intrinsicChebRadius_def]
    refine le_csInf ?_ ?_
    · refine ⟨_, qmiCenter N, hmem, rfl⟩
    · rintro _ ⟨C, _, rfl⟩
      rw [chebRadius_def, Metric.seminormChebyshevRadius_def]
      refine csInf_le ⟨0, by rintro _ ⟨_, _, rfl⟩; exact Metric.seminormEccentricity_nonneg _ _ _⟩
        ⟨C, Set.mem_univ C, ?_⟩
      rw [Metric.seminormEccentricity_def]
      simp [spectralNormSeminorm_apply]
  exact (hupp Z hZ).trans (hrad.symm.le.trans hrad_le_intr)

end QMIChebyshev

/-! ### 2. Inner and Outer Data QMIs (`lem:exp_qmi`) -/

section ExpQMI

private def dataQuadBlock {n m : Type*} {T : ℕ}
    (u : Fin T → m → ℝ) (x : Fin (T + 1) → n → ℝ) :
    Matrix (n ⊕ (n ⊕ m)) (Fin T) ℝ :=
  Matrix.fromRows (hankel1 (stateSuffix x)) (-dataMatrix u x)

/-- Inner QMI matrix `N_in` (`appendix.tex:262-274`). -/
def NIn {n m : Type*} [DecidableEq n] (ε : ℝ) (T : ℕ)
    (u : Fin T → m → ℝ) (x : Fin (T + 1) → n → ℝ) :
    Matrix (n ⊕ (n ⊕ m)) (n ⊕ (n ⊕ m)) ℝ :=
  Matrix.fromBlocks (ε ^ 2 • (1 : Matrix n n ℝ)) 0 0 0 -
    dataQuadBlock u x * (dataQuadBlock u x)ᵀ

/-- Outer QMI matrix `N_out` (`appendix.tex:276-288`). -/
def NOut {n m : Type*} [DecidableEq n] (ε : ℝ) (T : ℕ)
    (u : Fin T → m → ℝ) (x : Fin (T + 1) → n → ℝ) :
    Matrix (n ⊕ (n ⊕ m)) (n ⊕ (n ⊕ m)) ℝ :=
  Matrix.fromBlocks (((T : ℝ) * ε ^ 2) • (1 : Matrix n n ℝ)) 0 0 0 -
    dataQuadBlock u x * (dataQuadBlock u x)ᵀ

lemma NIn_isSymm {n m : Type*} [DecidableEq n] (ε : ℝ) (T : ℕ)
    (u : Fin T → m → ℝ) (x : Fin (T + 1) → n → ℝ) :
    (NIn ε T u x).IsSymm := by
  rw [NIn, Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose]
  congr 1
  ext (i | i) (j | j) <;> simp [Matrix.fromBlocks, Matrix.one_apply, eq_comm]

lemma NOut_isSymm {n m : Type*} [DecidableEq n] (ε : ℝ) (T : ℕ)
    (u : Fin T → m → ℝ) (x : Fin (T + 1) → n → ℝ) :
    (NOut ε T u x).IsSymm := by
  rw [NOut, Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose]
  congr 1
  ext (i | i) (j | j) <;> simp [Matrix.fromBlocks, Matrix.one_apply, eq_comm]

private lemma NIn_toBlocks₁₁ {n m : Type*} [DecidableEq n]
    (ε : ℝ) (T : ℕ) (u : Fin T → m → ℝ) (x : Fin (T + 1) → n → ℝ) :
    (NIn ε T u x).toBlocks₁₁ =
      ε ^ 2 • (1 : Matrix n n ℝ) - hankel1 (stateSuffix x) * (hankel1 (stateSuffix x))ᵀ := by
  ext i j
  simp [NIn, Matrix.toBlocks₁₁, dataQuadBlock, Matrix.mul_apply]

private lemma NIn_toBlocks₁₂ {n m : Type*} [DecidableEq n]
    (ε : ℝ) (T : ℕ) (u : Fin T → m → ℝ) (x : Fin (T + 1) → n → ℝ) :
    (NIn ε T u x).toBlocks₁₂ = hankel1 (stateSuffix x) * (dataMatrix u x)ᵀ := by
  ext i j
  simp [NIn, Matrix.toBlocks₁₂, dataQuadBlock, Matrix.mul_apply]

private lemma NIn_toBlocks₂₂ {n m : Type*} [DecidableEq n]
    (ε : ℝ) (T : ℕ) (u : Fin T → m → ℝ) (x : Fin (T + 1) → n → ℝ) :
    (NIn ε T u x).toBlocks₂₂ = -(dataMatrix u x * (dataMatrix u x)ᵀ) := by
  ext i j
  simp [NIn, Matrix.toBlocks₂₂, dataQuadBlock, Matrix.mul_apply]

private lemma NOut_toBlocks₁₁ {n m : Type*} [DecidableEq n]
    (ε : ℝ) (T : ℕ) (u : Fin T → m → ℝ) (x : Fin (T + 1) → n → ℝ) :
    (NOut ε T u x).toBlocks₁₁ =
      ((T : ℝ) * ε ^ 2) • (1 : Matrix n n ℝ) -
        hankel1 (stateSuffix x) * (hankel1 (stateSuffix x))ᵀ := by
  ext i j
  simp [NOut, Matrix.toBlocks₁₁, dataQuadBlock, Matrix.mul_apply]

private lemma NOut_toBlocks₁₂ {n m : Type*} [DecidableEq n]
    (ε : ℝ) (T : ℕ) (u : Fin T → m → ℝ) (x : Fin (T + 1) → n → ℝ) :
    (NOut ε T u x).toBlocks₁₂ = hankel1 (stateSuffix x) * (dataMatrix u x)ᵀ := by
  ext i j
  simp [NOut, Matrix.toBlocks₁₂, dataQuadBlock, Matrix.mul_apply]

private lemma NOut_toBlocks₂₂ {n m : Type*} [DecidableEq n]
    (ε : ℝ) (T : ℕ) (u : Fin T → m → ℝ) (x : Fin (T + 1) → n → ℝ) :
    (NOut ε T u x).toBlocks₂₂ = -(dataMatrix u x * (dataMatrix u x)ᵀ) := by
  ext i j
  simp [NOut, Matrix.toBlocks₂₂, dataQuadBlock, Matrix.mul_apply]

private lemma residualMat_eq_fromRows_mul {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n]
    {T : ℕ} (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (u : Fin T → m → ℝ) (x : Fin (T + 1) → n → ℝ) :
    (Matrix.fromRows (1 : Matrix n n ℝ) (Matrix.fromCols A B)ᵀ)ᵀ * dataQuadBlock u x =
      hankel1 (stateSuffix x) - Matrix.fromCols A B * dataMatrix u x := by
  ext i t
  simp only [Matrix.mul_apply, Matrix.sub_apply, Fintype.sum_sum_type, Matrix.transpose_apply,
    Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, dataQuadBlock, dataMatrix_def,
    Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr, Matrix.one_apply, Matrix.neg_apply,
    mul_neg, Finset.sum_neg_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  abel

private lemma quadMatForm_NIn_eq {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n]
    (ε : ℝ) {T : ℕ} (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (u : Fin T → m → ℝ) (x : Fin (T + 1) → n → ℝ) :
    let W := hankel1 (stateSuffix x) - Matrix.fromCols A B * dataMatrix u x
    Matrix.quadMatForm (NIn ε T u x) (Matrix.fromCols A B)ᵀ =
      ε ^ 2 • (1 : Matrix n n ℝ) - W * Wᵀ := by
  intro W
  have h1 : (Matrix.fromRows (1 : Matrix n n ℝ) (Matrix.fromCols A B)ᵀ)ᵀ *
      Matrix.fromBlocks (ε ^ 2 • (1 : Matrix n n ℝ)) 0 0 0 *
      Matrix.fromRows (1 : Matrix n n ℝ) (Matrix.fromCols A B)ᵀ =
      ε ^ 2 • (1 : Matrix n n ℝ) := by
    ext i j
    simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromBlocks, Matrix.one_apply]
  have hres := residualMat_eq_fromRows_mul A B u x
  have h2 : (Matrix.fromRows (1 : Matrix n n ℝ) (Matrix.fromCols A B)ᵀ)ᵀ *
      (dataQuadBlock u x * (dataQuadBlock u x)ᵀ) *
      Matrix.fromRows (1 : Matrix n n ℝ) (Matrix.fromCols A B)ᵀ = W * Wᵀ := by
    calc (Matrix.fromRows (1 : Matrix n n ℝ) (Matrix.fromCols A B)ᵀ)ᵀ *
            (dataQuadBlock u x * (dataQuadBlock u x)ᵀ) *
            Matrix.fromRows (1 : Matrix n n ℝ) (Matrix.fromCols A B)ᵀ
        = ((Matrix.fromRows (1 : Matrix n n ℝ) (Matrix.fromCols A B)ᵀ)ᵀ * dataQuadBlock u x) *
            ((dataQuadBlock u x)ᵀ * Matrix.fromRows (1 : Matrix n n ℝ) (Matrix.fromCols A B)ᵀ) := by
            simp only [Matrix.mul_assoc]
      _ = ((Matrix.fromRows (1 : Matrix n n ℝ) (Matrix.fromCols A B)ᵀ)ᵀ * dataQuadBlock u x) *
            ((Matrix.fromRows (1 : Matrix n n ℝ) (Matrix.fromCols A B)ᵀ)ᵀ *
              dataQuadBlock u x)ᵀ := by
            rw [Matrix.transpose_mul, Matrix.transpose_transpose]
      _ = W * Wᵀ := by rw [hres]
  rw [Matrix.quadMatForm_def, NIn, Matrix.mul_sub, Matrix.sub_mul, h1, h2]

private lemma quadMatForm_NOut_eq {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n]
    (ε : ℝ) {T : ℕ} (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (u : Fin T → m → ℝ) (x : Fin (T + 1) → n → ℝ) :
    let W := hankel1 (stateSuffix x) - Matrix.fromCols A B * dataMatrix u x
    Matrix.quadMatForm (NOut ε T u x) (Matrix.fromCols A B)ᵀ =
      ((T : ℝ) * ε ^ 2) • (1 : Matrix n n ℝ) - W * Wᵀ := by
  intro W
  have h1 : (Matrix.fromRows (1 : Matrix n n ℝ) (Matrix.fromCols A B)ᵀ)ᵀ *
      Matrix.fromBlocks (((T : ℝ) * ε ^ 2) • (1 : Matrix n n ℝ)) 0 0 0 *
      Matrix.fromRows (1 : Matrix n n ℝ) (Matrix.fromCols A B)ᵀ =
      ((T : ℝ) * ε ^ 2) • (1 : Matrix n n ℝ) := by
    ext i j
    simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromBlocks, Matrix.one_apply]
  have hres := residualMat_eq_fromRows_mul A B u x
  have h2 : (Matrix.fromRows (1 : Matrix n n ℝ) (Matrix.fromCols A B)ᵀ)ᵀ *
      (dataQuadBlock u x * (dataQuadBlock u x)ᵀ) *
      Matrix.fromRows (1 : Matrix n n ℝ) (Matrix.fromCols A B)ᵀ = W * Wᵀ := by
    calc (Matrix.fromRows (1 : Matrix n n ℝ) (Matrix.fromCols A B)ᵀ)ᵀ *
            (dataQuadBlock u x * (dataQuadBlock u x)ᵀ) *
            Matrix.fromRows (1 : Matrix n n ℝ) (Matrix.fromCols A B)ᵀ
        = ((Matrix.fromRows (1 : Matrix n n ℝ) (Matrix.fromCols A B)ᵀ)ᵀ * dataQuadBlock u x) *
            ((dataQuadBlock u x)ᵀ * Matrix.fromRows (1 : Matrix n n ℝ) (Matrix.fromCols A B)ᵀ) := by
            simp only [Matrix.mul_assoc]
      _ = ((Matrix.fromRows (1 : Matrix n n ℝ) (Matrix.fromCols A B)ᵀ)ᵀ * dataQuadBlock u x) *
            ((Matrix.fromRows (1 : Matrix n n ℝ) (Matrix.fromCols A B)ᵀ)ᵀ *
              dataQuadBlock u x)ᵀ := by
            rw [Matrix.transpose_mul, Matrix.transpose_transpose]
      _ = W * Wᵀ := by rw [hres]
  rw [Matrix.quadMatForm_def, NOut, Matrix.mul_sub, Matrix.sub_mul, h1, h2]

/-- **Inner QMI inclusion (`lem:exp_qmi`, `appendix.tex:295`)**:
if `[A  B]ᵀ ∈ Z_{n+m}(N_in)`, then `(A, B) ∈ Σ_D`. -/
theorem mem_consistentSystems_of_transpose_mem_qmiSet_NIn {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] {ε : ℝ} (hε : 0 ≤ ε) {T : ℕ}
    {u : Fin T → m → ℝ} {x : Fin (T + 1) → n → ℝ} {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    (hmem : (Matrix.fromCols A B)ᵀ ∈ qmiSet (NIn ε T u x)) :
    (A, B) ∈ consistentSystems ε T u x := by
  rw [mem_consistentSystems_iff, mem_restrictedBehavior_iff hε]
  dsimp only
  rw [mem_qmiSet_iff, quadMatForm_NIn_eq] at hmem
  let W := hankel1 (stateSuffix x) - Matrix.fromCols A B * dataMatrix u x
  let w : Fin T → n → ℝ := fun t i ↦ W i t
  refine ⟨w, fun t₀ ↦ ?_, fun t ↦ ?_⟩
  · let y : n → ℝ := w t₀
    have hpsd : 0 ≤ y ⬝ᵥ (ε ^ 2 • (1 : Matrix n n ℝ) - W * Wᵀ) *ᵥ y := by
      simpa only [star_trivial] using hmem.dotProduct_mulVec_nonneg y
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec,
      Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
      dotProduct_mul_transpose_self] at hpsd
    have hsingle : (y ⬝ᵥ y) ^ 2 ≤ ε ^ 2 * (y ⬝ᵥ y) := by
      have hterm : (y ⬝ᵥ fun i ↦ W i t₀) ^ 2 ≤ ∑ t : Fin T, (y ⬝ᵥ fun i ↦ W i t) ^ 2 :=
        Finset.single_le_sum (f := fun t : Fin T ↦ (y ⬝ᵥ fun i ↦ W i t) ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ t₀)
      have h1 : (y ⬝ᵥ fun i ↦ W i t₀) = y ⬝ᵥ y := rfl
      rw [h1] at hterm
      linarith
    have hdot_le : y ⬝ᵥ y ≤ ε ^ 2 := by
      by_cases hy0 : y ⬝ᵥ y = 0
      · rw [hy0]; exact sq_nonneg ε
      · have hpos : 0 < y ⬝ᵥ y := lt_of_le_of_ne
          (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _) (Ne.symm hy0)
        rw [sq] at hsingle
        exact le_of_mul_le_mul_right hsingle hpos
    rw [euclidNorm_def]
    calc Real.sqrt (w t₀ ⬝ᵥ w t₀) ≤ Real.sqrt (ε ^ 2) := Real.sqrt_le_sqrt hdot_le
      _ = ε := Real.sqrt_sq hε
  · ext i
    have hW : w t i = x t.succ i - (A *ᵥ x t.castSucc + B *ᵥ u t) i := by
      simp only [w, W, Matrix.sub_apply, hankel1_apply, stateSuffix_apply]
      rw [Matrix.mul_apply, Fintype.sum_sum_type, dataMatrix_def]
      simp only [Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, Matrix.fromCols_apply_inl,
        Matrix.fromCols_apply_inr, statePrefix_apply, hankel1_apply, Pi.add_apply, Matrix.mulVec,
        dotProduct]
    rw [Pi.add_apply, hW]
    ring

/-- **Outer QMI inclusion (`lem:exp_qmi`, `appendix.tex:299`)**:
if `(A, B) ∈ Σ_D`, then `[A  B]ᵀ ∈ Z_{n+m}(N_out)`. -/
theorem transpose_mem_qmiSet_NOut_of_mem_consistentSystems {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] {ε : ℝ} (hε : 0 ≤ ε) {T : ℕ}
    {u : Fin T → m → ℝ} {x : Fin (T + 1) → n → ℝ} {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    (hmem : (A, B) ∈ consistentSystems ε T u x) :
    (Matrix.fromCols A B)ᵀ ∈ qmiSet (NOut ε T u x) := by
  rw [mem_consistentSystems_iff, mem_restrictedBehavior_iff hε] at hmem
  dsimp only at hmem
  obtain ⟨w, hw, hx⟩ := hmem
  rw [mem_qmiSet_iff, quadMatForm_NOut_eq]
  let W := hankel1 (stateSuffix x) - Matrix.fromCols A B * dataMatrix u x
  have hW_eq : ∀ t : Fin T, (fun i ↦ W i t) = w t := by
    intro t
    ext i
    have hxt := congr_fun (hx t) i
    simp only [W, Matrix.sub_apply, hankel1_apply, stateSuffix_apply]
    rw [Matrix.mul_apply, Fintype.sum_sum_type, dataMatrix_def]
    simp only [Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, Matrix.fromCols_apply_inl,
      Matrix.fromCols_apply_inr, statePrefix_apply, hankel1_apply]
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct] at hxt
    linarith
  have hsym : (((T : ℝ) * ε ^ 2) • (1 : Matrix n n ℝ) - W * Wᵀ).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one,
      Matrix.transpose_mul, Matrix.transpose_transpose]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.isHermitian_iff_isSymm.mpr hsym)
    fun y ↦ ?_
  change 0 ≤ y ⬝ᵥ (((T : ℝ) * ε ^ 2) • (1 : Matrix n n ℝ) - W * Wᵀ) *ᵥ y
  rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_smul, smul_eq_mul, dotProduct_mul_transpose_self]
  have hsum_le : ∑ t : Fin T, (y ⬝ᵥ fun i ↦ W i t) ^ 2 ≤ ((T : ℝ) * ε ^ 2) * (y ⬝ᵥ y) := by
    calc ∑ t : Fin T, (y ⬝ᵥ fun i ↦ W i t) ^ 2
        = ∑ t : Fin T, (y ⬝ᵥ w t) ^ 2 := by
            refine Finset.sum_congr rfl fun t _ ↦ ?_; rw [hW_eq t]
      _ ≤ ∑ t : Fin T, (euclidNorm y * euclidNorm (w t)) ^ 2 := by
            refine Finset.sum_le_sum fun t _ ↦ ?_
            rw [← sq_abs (y ⬝ᵥ w t)]
            exact pow_le_pow_left₀ (abs_nonneg _) (abs_dotProduct_le_euclidNorm _ _) 2
      _ ≤ ∑ _t : Fin T, ((y ⬝ᵥ y) * ε ^ 2) := by
            refine Finset.sum_le_sum fun t _ ↦ ?_
            rw [mul_pow, euclidNorm_sq]
            have hwt : euclidNorm (w t) ^ 2 ≤ ε ^ 2 :=
              pow_le_pow_left₀ (euclidNorm_nonneg _) (hw t) 2
            exact mul_le_mul_of_nonneg_left hwt (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
      _ = ((T : ℝ) * ε ^ 2) * (y ⬝ᵥ y) := by
            simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
  linarith

end ExpQMI

/-! ### 3. Noisy Consistency Radius Bounds (`lem:noisy_rad_lower`) -/

section NoisyRadLower

private lemma dataMatrix_rank_le {n m : Type*} [Fintype n] [Fintype m]
    {T : ℕ} (u : Fin T → m → ℝ) (x : Fin (T + 1) → n → ℝ) :
    (dataMatrix u x).rank ≤ Fintype.card (n ⊕ m) := by
  classical
  rw [← Matrix.rank_transpose, Matrix.rank_eq_finrank_range_toEuclideanLin]
  exact (LinearMap.finrank_range_le _).trans_eq (finrank_euclideanSpace (𝕜 := ℝ))

private lemma nOut_schur_setup {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] {ε : ℝ} (hε : 0 ≤ ε) {T : ℕ}
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {u : Fin T → m → ℝ} {x : Fin (T + 1) → n → ℝ}
    (hD : (A, B) ∈ consistentSystems ε T u x) (hpos : 0 < sigmaD u x) :
    (dataMatrix u x).rank = Fintype.card (n ⊕ m) ∧
      (-(NOut ε T u x).toBlocks₂₂).PosDef ∧
      (qmiSchur (NOut ε T u x)).PosSemidef := by
  have hrank_pos : Fintype.card n + Fintype.card m - 1 < (dataMatrix u x).rank := by
    rwa [← Matrix.singularValue_pos_iff (dataMatrix u x), ← sigmaD_def]
  have hrank : (dataMatrix u x).rank = Fintype.card (n ⊕ m) := by
    have hle := dataMatrix_rank_le u x
    simp only [Fintype.card_sum] at hle ⊢
    omega
  have hP₂ : (-(NOut ε T u x).toBlocks₂₂).PosDef := by
    rw [NOut_toBlocks₂₂, neg_neg]
    exact posDef_mul_transpose_self_of_rank_eq hrank
  have hZ0 : (Matrix.fromCols A B)ᵀ ∈ qmiSet (NOut ε T u x) :=
    transpose_mem_qmiSet_NOut_of_mem_consistentSystems hε hD
  have hQ : (qmiSchur (NOut ε T u x)).PosSemidef := by
    have hschur := Matrix.quadMatForm_eq_schur_sub (NOut_isSymm ε T u x) hP₂ (Matrix.fromCols A B)ᵀ
    dsimp only at hschur
    have hq : qmiSchur (NOut ε T u x) = Matrix.quadMatForm (NOut ε T u x) (Matrix.fromCols A B)ᵀ +
        ((Matrix.fromCols A B)ᵀ - qmiCenter (NOut ε T u x))ᵀ *
          (-(NOut ε T u x).toBlocks₂₂) *
          ((Matrix.fromCols A B)ᵀ - qmiCenter (NOut ε T u x)) := by
      rw [qmiSchur_def, qmiCenter_def]; rw [hschur]; abel
    rw [hq]
    refine hZ0.add ?_
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hP₂.posSemidef.conjTranspose_mul_mul_same ((Matrix.fromCols A B)ᵀ - qmiCenter (NOut ε T u x))
  exact ⟨hrank, hP₂, hQ⟩

/-- **Lemma 1(a) part 1 (`lem:noisy_rad_lower(a)`, `UED_noisy.tex:44`)**:
for any consistent dataset `(u, x) ∈ B_T(A, B)`, `Σ_D` is bounded iff `σ_D > 0`. -/
theorem consistentSystems_isBounded_iff_sigmaD_pos {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] [Nonempty n] [Nonempty m]
    {ε : ℝ} (hε : 0 ≤ ε) {T : ℕ} {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {u : Fin T → m → ℝ} {x : Fin (T + 1) → n → ℝ}
    (hD : (A, B) ∈ consistentSystems ε T u x) :
    Bornology.IsBounded (consistentSystems ε T u x) ↔ 0 < sigmaD u x := by
  constructor
  · intro hbdd
    by_contra! hle
    have hsigma0 : sigmaD u x = 0 := le_antisymm hle (sigmaD_nonneg u x)
    have hrank_lt : (dataMatrix u x).rank < Fintype.card (n ⊕ m) := by
      have hnot : ¬ (Fintype.card n + Fintype.card m - 1 < (dataMatrix u x).rank) := by
        rw [← Matrix.singularValue_pos_iff (dataMatrix u x), ← sigmaD_def, hsigma0]
        exact lt_irrefl 0
      have hle_rank := dataMatrix_rank_le u x
      have hcard : Fintype.card (n ⊕ m) = Fintype.card n + Fintype.card m := Fintype.card_sum
      have hpos : 0 < Fintype.card (n ⊕ m) := Fintype.card_pos
      omega
    have hnot_inj : ¬ Function.Injective (dataMatrix u x).vecMul := by
      rw [← Matrix.rank_eq_card_iff_vecMul_injective]
      exact hrank_lt.ne
    have hker : ∃ z : n ⊕ m → ℝ, z ≠ 0 ∧ (dataMatrix u x).vecMul z = 0 := by
      have hker_ne : LinearMap.ker (dataMatrix u x)ᵀ.mulVecLin ≠ ⊥ := by
        rw [ne_eq, LinearMap.ker_eq_bot]
        intro hinj
        apply hnot_inj
        intro z₁ z₂ hz
        apply hinj
        change (dataMatrix u x)ᵀ *ᵥ z₁ = (dataMatrix u x)ᵀ *ᵥ z₂
        rwa [Matrix.mulVec_transpose, Matrix.mulVec_transpose]
      obtain ⟨z, hz_mem, hz_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
      refine ⟨z, hz_ne, ?_⟩
      rw [← Matrix.mulVec_transpose]
      exact hz_mem
    obtain ⟨z, hz_ne, hz_mul⟩ := hker
    obtain ⟨i₀⟩ := ‹Nonempty n›
    let e₀ : n → ℝ := fun i ↦ if i = i₀ then 1 else 0
    let F : Matrix n n ℝ := Matrix.of fun i j ↦ e₀ i * z (Sum.inl j)
    let G : Matrix n m ℝ := Matrix.of fun i j ↦ e₀ i * z (Sum.inr j)
    have hFG_ne : (F, G) ≠ 0 := by
      intro h0
      apply hz_ne
      ext (j | j)
      · have := congrArg (fun p : Matrix n n ℝ × Matrix n m ℝ ↦ p.1 i₀ j) h0
        simpa [F, e₀] using this
      · have := congrArg (fun p : Matrix n n ℝ × Matrix n m ℝ ↦ p.2 i₀ j) h0
        simpa [G, e₀] using this
    have hFG_norm_pos : 0 < pairSpectralNorm (F, G) := by
      by_contra! hle0
      have hz0 : pairSpectralNorm (F, G) = 0 := le_antisymm hle0 (pairSpectralNorm_nonneg _)
      exact hFG_ne ((pairSpectralNorm_eq_zero_iff (F, G)).mp hz0)
    have hD_beh := hD
    rw [mem_consistentSystems_iff, mem_restrictedBehavior_iff hε] at hD_beh
    dsimp only at hD_beh
    obtain ⟨w, hw, hx⟩ := hD_beh
    have hmem_all : ∀ α : ℝ, (A + α • F, B + α • G) ∈ consistentSystems ε T u x := by
      intro α
      rw [mem_consistentSystems_iff, mem_restrictedBehavior_iff hε]
      dsimp only
      refine ⟨w, hw, fun t ↦ ?_⟩
      have hzero : F *ᵥ x t.castSucc + G *ᵥ u t = 0 := by
        ext i
        have ht := congr_fun hz_mul t
        rw [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, dataMatrix_def] at ht
        simp only [Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, hankel1_apply,
          statePrefix_apply, Pi.zero_apply] at ht
        simp only [Pi.add_apply, Matrix.mulVec, dotProduct, F, G, Matrix.of_apply, Pi.zero_apply]
        simp_rw [mul_assoc, ← Finset.mul_sum]
        rw [← mul_add, ht, mul_zero]
      have hstep : (A + α • F) *ᵥ x t.castSucc + (B + α • G) *ᵥ u t =
          A *ᵥ x t.castSucc + B *ᵥ u t := by
        rw [Matrix.add_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec]
        have h1 : α • (F *ᵥ x t.castSucc) + α • (G *ᵥ u t) = 0 := by
          rw [← smul_add, hzero, smul_zero]
        ext i
        have hi := congr_fun h1 i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linarith
      rw [hstep]
      exact hx t
    rw [isBounded_pair_iff_pairSpectralNorm] at hbdd
    obtain ⟨R, hR⟩ := hbdd
    have hR0 : 0 ≤ R := by linarith [pairSpectralNorm_nonneg (A, B), hR (A, B) hD]
    let α : ℝ := (R + pairSpectralNorm (A, B) + 1) / pairSpectralNorm (F, G)
    have hRα := hR (A + α • F, B + α • G) (hmem_all α)
    have htri : pairSpectralNorm (α • (F, G)) ≤
        pairSpectralNorm (A + α • F, B + α • G) + pairSpectralNorm (A, B) := by
      have heq : (fromColsLinearEquiv n m) (α • (F, G)) =
          (fromColsLinearEquiv n m) (A + α • F, B + α • G) - (fromColsLinearEquiv n m) (A, B) := by
        ext i (j | j) <;> simp
      rw [pairSpectralNorm_def, pairSpectralNorm_def, pairSpectralNorm_def,
        ← fromColsLinearEquiv_apply, heq, fromColsLinearEquiv_apply, fromColsLinearEquiv_apply]
      exact Matrix.spectralNorm_sub_le _ _
    have hα_pos : 0 < α :=
      div_pos (by linarith [pairSpectralNorm_nonneg (A, B), hR0]) hFG_norm_pos
    have hnormα : pairSpectralNorm (α • (F, G)) = R + pairSpectralNorm (A, B) + 1 := by
      rw [pairSpectralNorm_def]
      change Matrix.spectralNorm (Matrix.fromCols (α • F) (α • G)) =
        R + pairSpectralNorm (A, B) + 1
      rw [show Matrix.fromCols (α • F) (α • G) = α • Matrix.fromCols F G from
          by ext i (j | j) <;> simp,
        Matrix.spectralNorm_smul, abs_of_pos hα_pos, ← pairSpectralNorm_def (F, G)]
      exact div_mul_cancel₀ _ hFG_norm_pos.ne'
    linarith
  · intro hpos
    obtain ⟨_, hP₂, hQ⟩ := nOut_schur_setup hε hD hpos
    obtain ⟨hbdd_qmi, _⟩ := qmiSet_chebRadius_eq (NOut_isSymm ε T u x) hP₂ hQ
    rw [isBounded_matrix_iff_spectralNorm] at hbdd_qmi
    obtain ⟨R, hR⟩ := hbdd_qmi
    rw [isBounded_pair_iff_pairSpectralNorm]
    refine ⟨R, fun p hp ↦ ?_⟩
    rw [pairSpectralNorm_def, ← Matrix.spectralNorm_transpose]
    exact hR _ (transpose_mem_qmiSet_NOut_of_mem_consistentSystems hε hp)

/-- **Lemma 1(a) part 2 (`lem:noisy_rad_lower(a)`, `UED_noisy.tex:44`)**:
when `σ_D > 0` and `(u, x) ∈ B_T(A, B)`, `rad Σ_D ≤ √T · ε / σ_D`. -/
theorem consistentSystems_sysChebRadius_le {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] [Nonempty n] [Nonempty m]
    {ε : ℝ} (hε : 0 ≤ ε) {T : ℕ} {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {u : Fin T → m → ℝ} {x : Fin (T + 1) → n → ℝ}
    (hD : (A, B) ∈ consistentSystems ε T u x) (hpos : 0 < sigmaD u x) :
    sysChebERadius (consistentSystems ε T u x) ≤
        ENNReal.ofReal (Real.sqrt T * ε / sigmaD u x) ∧
      sysChebRadius (consistentSystems ε T u x) ≤ Real.sqrt T * ε / sigmaD u x := by
  obtain ⟨hrank, hP₂, hQ⟩ := nOut_schur_setup hε hD hpos
  have hQ_le : Matrix.spectralNorm (qmiSchur (NOut ε T u x)) ≤ (T : ℝ) * ε ^ 2 := by
    obtain ⟨v, hv_dot, hv_eig⟩ := posSemidef_exists_unit_eigenvector_spectralNorm hQ
    let X₁ : Matrix n (Fin T) ℝ := hankel1 (stateSuffix x)
    let Z : Matrix (n ⊕ m) (Fin T) ℝ := dataMatrix u x
    let P₂ : Matrix (n ⊕ m) (n ⊕ m) ℝ := Z * Zᵀ
    have hP₂_eq : -(NOut ε T u x).toBlocks₂₂ = P₂ := by rw [NOut_toBlocks₂₂, neg_neg]
    have hP₂_let : P₂.PosDef := hP₂_eq ▸ hP₂
    have hschur_eq : qmiSchur (NOut ε T u x) =
        ((T : ℝ) * ε ^ 2) • (1 : Matrix n n ℝ) - X₁ * (1 - Zᵀ * P₂⁻¹ * Z) * X₁ᵀ := by
      have h11 : (NOut ε T u x).toBlocks₁₁ = ((T : ℝ) * ε ^ 2) • (1 : Matrix n n ℝ) - X₁ * X₁ᵀ :=
        NOut_toBlocks₁₁ ε T u x
      have h12 : (NOut ε T u x).toBlocks₁₂ = X₁ * Zᵀ := NOut_toBlocks₁₂ ε T u x
      rw [qmiSchur_def, h11, h12, hP₂_eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
        Matrix.transpose_mul, Matrix.transpose_transpose]
      simp only [Matrix.mul_assoc]
      abel
    have hproj_psd : (1 - Zᵀ * P₂⁻¹ * Z).PosSemidef := by
      let Pproj : Matrix (Fin T) (Fin T) ℝ := 1 - Zᵀ * P₂⁻¹ * Z
      have hP₂_inv_sym : P₂⁻¹.IsSymm :=
        Matrix.isHermitian_iff_isSymm.mp hP₂_let.inv.isHermitian
      have hPproj_sym : Pproj.IsSymm := by
        rw [Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul,
          Matrix.transpose_mul, Matrix.transpose_transpose, hP₂_inv_sym.eq, ← Matrix.mul_assoc]
      have hP₂_mul_inv : P₂ * P₂⁻¹ = 1 :=
        Matrix.mul_nonsing_inv P₂ ((Matrix.isUnit_iff_isUnit_det P₂).mp hP₂_let.isUnit)
      have hPproj_idem : Pproj * Pproj = Pproj := by
        change (1 - Zᵀ * P₂⁻¹ * Z) * (1 - Zᵀ * P₂⁻¹ * Z) = 1 - Zᵀ * P₂⁻¹ * Z
        calc (1 - Zᵀ * P₂⁻¹ * Z) * (1 - Zᵀ * P₂⁻¹ * Z)
            = 1 - Zᵀ * P₂⁻¹ * Z - Zᵀ * P₂⁻¹ * Z +
                Zᵀ * P₂⁻¹ * (Z * Zᵀ) * P₂⁻¹ * Z := by
                simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one,
                  Matrix.mul_assoc]
                abel
          _ = 1 - Zᵀ * P₂⁻¹ * Z := by
                have hZZ : Z * Zᵀ = P₂ := rfl
                have hassoc : Zᵀ * P₂⁻¹ * (Z * Zᵀ) * P₂⁻¹ * Z =
                    Zᵀ * (P₂⁻¹ * (P₂ * P₂⁻¹)) * Z := by
                  rw [hZZ]; simp only [Matrix.mul_assoc]
                rw [hassoc, hP₂_mul_inv, Matrix.mul_one]
                abel
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
        (Matrix.isHermitian_iff_isSymm.mpr hPproj_sym) fun y ↦ ?_
      rw [star_trivial]
      have hsq : y ⬝ᵥ Pproj *ᵥ y = (Pproj *ᵥ y) ⬝ᵥ (Pproj *ᵥ y) := by
        calc y ⬝ᵥ Pproj *ᵥ y = y ⬝ᵥ (Pproj * Pproj) *ᵥ y := by rw [hPproj_idem]
          _ = y ⬝ᵥ Pproj *ᵥ (Pproj *ᵥ y) := by rw [Matrix.mulVec_mulVec]
          _ = (Pprojᵀ *ᵥ y) ⬝ᵥ (Pproj *ᵥ y) := by
                rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
          _ = (Pproj *ᵥ y) ⬝ᵥ (Pproj *ᵥ y) := by rw [hPproj_sym.eq]
      rw [hsq]
      exact Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    have hmid_nonneg : 0 ≤ v ⬝ᵥ (X₁ * (1 - Zᵀ * P₂⁻¹ * Z) * X₁ᵀ) *ᵥ v := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose]
      simpa only [star_trivial] using hproj_psd.dotProduct_mulVec_nonneg (X₁ᵀ *ᵥ v)
    have hv_val : v ⬝ᵥ qmiSchur (NOut ε T u x) *ᵥ v =
        Matrix.spectralNorm (qmiSchur (NOut ε T u x)) := by
      rw [hv_eig, dotProduct_smul, smul_eq_mul, hv_dot, mul_one]
    rw [← hv_val, hschur_eq, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec,
      Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, hv_dot, mul_one]
    linarith
  have hP₂_sing : (NOut ε T u x).toBlocks₂₂.singularValue (Fintype.card (n ⊕ m) - 1) =
      sigmaD u x ^ 2 := by
    rw [NOut_toBlocks₂₂, singularValue_neg_eq, singularValue_mul_transpose_self_eq_sq hrank,
      sigmaD_def, Fintype.card_sum]
  have hrad_le : Real.sqrt (Matrix.spectralNorm (qmiSchur (NOut ε T u x)) /
      (NOut ε T u x).toBlocks₂₂.singularValue (Fintype.card (n ⊕ m) - 1)) ≤
      Real.sqrt T * ε / sigmaD u x := by
    rw [hP₂_sing]
    have hdiv : Matrix.spectralNorm (qmiSchur (NOut ε T u x)) / sigmaD u x ^ 2 ≤
        (T : ℝ) * ε ^ 2 / sigmaD u x ^ 2 :=
      div_le_div_of_nonneg_right hQ_le (sq_nonneg _)
    calc Real.sqrt (Matrix.spectralNorm (qmiSchur (NOut ε T u x)) / sigmaD u x ^ 2)
        ≤ Real.sqrt ((T : ℝ) * ε ^ 2 / sigmaD u x ^ 2) := Real.sqrt_le_sqrt hdiv
      _ = Real.sqrt ((Real.sqrt T * ε / sigmaD u x) ^ 2) := by
          congr 1
          rw [div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg T)]
      _ = Real.sqrt T * ε / sigmaD u x :=
          Real.sqrt_sq (div_nonneg (mul_nonneg (Real.sqrt_nonneg _) hε) hpos.le)
  have hE_le : sysChebERadius (consistentSystems ε T u x) ≤
      ENNReal.ofReal (Real.sqrt T * ε / sigmaD u x) := by
    have hsub : (fun p : Matrix n n ℝ × Matrix n m ℝ ↦ Matrix.fromCols p.1 p.2) ''
        consistentSystems ε T u x ⊆
        Matrix.transpose '' qmiSet (NOut ε T u x) := by
      rintro _ ⟨p, hp, rfl⟩
      refine ⟨(Matrix.fromCols p.1 p.2)ᵀ,
        transpose_mem_qmiSet_NOut_of_mem_consistentSystems hε hp, Matrix.transpose_transpose _⟩
    calc sysChebERadius (consistentSystems ε T u x)
        = chebERadius ((fun p : Matrix n n ℝ × Matrix n m ℝ ↦ Matrix.fromCols p.1 p.2) ''
            consistentSystems ε T u x) := sysChebERadius_def _
      _ ≤ chebERadius (Matrix.transpose '' qmiSet (NOut ε T u x)) := chebERadius_mono hsub
      _ = chebERadius (qmiSet (NOut ε T u x)) := chebERadius_transpose_image _
      _ = ENNReal.ofReal (Real.sqrt (Matrix.spectralNorm (qmiSchur (NOut ε T u x)) /
            (NOut ε T u x).toBlocks₂₂.singularValue (Fintype.card (n ⊕ m) - 1))) :=
          qmiSet_chebERadius_eq (NOut_isSymm ε T u x) hP₂ hQ
      _ ≤ ENNReal.ofReal (Real.sqrt T * ε / sigmaD u x) := ENNReal.ofReal_le_ofReal hrad_le
  refine ⟨hE_le, ?_⟩
  have hbdd := (consistentSystems_isBounded_iff_sigmaD_pos hε hD).mpr hpos
  rw [sysChebERadius_eq_ofReal_sysChebRadius ⟨(A, B), hD⟩ hbdd] at hE_le
  exact (ENNReal.ofReal_le_ofReal_iff (div_nonneg (mul_nonneg (Real.sqrt_nonneg _) hε) hpos.le)).mp
    hE_le

/-- **Lemma 1(b) (`lem:noisy_rad_lower(b)`, `UED_noisy.tex:45`)**:
for every `(A, B)` and every `u`, there exists `D ∈ 𝔓(A, B, u)` such that either `Σ_D` is
unbounded, or `σ_D > 0` and `rad Σ_D ≥ ε / σ_D`. -/
theorem exists_restrictedBehavior_unbounded_or_sysChebRadius_ge {n m : Type*} [Fintype n]
    [Fintype m] [DecidableEq n] [DecidableEq m] [Nonempty n] [Nonempty m]
    {ε : ℝ} (hε : 0 ≤ ε) {T : ℕ} (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (u : Fin T → m → ℝ) :
    ∃ x : Fin (T + 1) → n → ℝ,
      (u, x) ∈ restrictedBehavior A B ε T ∧
        (¬ Bornology.IsBounded (consistentSystems ε T u x) ∨
          (0 < sigmaD u x ∧ ε / sigmaD u x ≤ sysChebRadius (consistentSystems ε T u x))) := by
  let xNat : ℕ → n → ℝ := fun t ↦ Nat.rec 0 (fun s prev ↦ A *ᵥ prev + B *ᵥ extendFin u s) t
  let x : Fin (T + 1) → n → ℝ := fun t ↦ xNat t
  have hx_step : ∀ t : Fin T, x t.succ = A *ᵥ x t.castSucc + B *ᵥ u t := fun t ↦ by
    simp only [x, xNat, Fin.val_succ, Fin.val_castSucc, extendFin_fin]
  have hmem_beh : (u, x) ∈ restrictedBehavior A B ε T := by
    rw [mem_restrictedBehavior_iff hε]
    exact ⟨0, fun _ ↦ by simp [hε], fun t ↦ by simp [hx_step t]⟩
  have hmem_cons : (A, B) ∈ consistentSystems ε T u x := mem_consistentSystems_iff.mpr hmem_beh
  refine ⟨x, hmem_beh, ?_⟩
  by_cases hpos : 0 < sigmaD u x
  · right
    refine ⟨hpos, ?_⟩
    have hrank_pos : Fintype.card n + Fintype.card m - 1 < (dataMatrix u x).rank := by
      rwa [← Matrix.singularValue_pos_iff (dataMatrix u x), ← sigmaD_def]
    have hrank : (dataMatrix u x).rank = Fintype.card (n ⊕ m) := by
      have hle := dataMatrix_rank_le u x
      simp only [Fintype.card_sum] at hle ⊢
      omega
    have hP₂ : (-(NIn ε T u x).toBlocks₂₂).PosDef := by
      rw [NIn_toBlocks₂₂, neg_neg]
      exact posDef_mul_transpose_self_of_rank_eq hrank
    have hsuf : hankel1 (stateSuffix x) = Matrix.fromCols A B * dataMatrix u x := by
      ext i t
      have ht := congr_fun (hx_step t) i
      rw [hankel1_apply, stateSuffix_apply, ht]
      rw [Matrix.mul_apply, Fintype.sum_sum_type, dataMatrix_def]
      simp only [Pi.add_apply, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr,
        Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, hankel1_apply, statePrefix_apply,
        Matrix.mulVec, dotProduct]
    have hQ_eq : qmiSchur (NIn ε T u x) = ε ^ 2 • (1 : Matrix n n ℝ) := by
      let Z := dataMatrix u x
      let P₂ := Z * Zᵀ
      let M := Matrix.fromCols A B
      have hP₂_eq : -(NIn ε T u x).toBlocks₂₂ = P₂ := by rw [NIn_toBlocks₂₂, neg_neg]
      have hP₂_let : P₂.PosDef := hP₂_eq ▸ hP₂
      have hP₂_inv : P₂ * P₂⁻¹ = 1 :=
        Matrix.mul_nonsing_inv P₂ ((Matrix.isUnit_iff_isUnit_det P₂).mp hP₂_let.isUnit)
      have h11 : (NIn ε T u x).toBlocks₁₁ = ε ^ 2 • (1 : Matrix n n ℝ) - (M * Z) * (M * Z)ᵀ := by
        rw [NIn_toBlocks₁₁, hsuf]
      have h12 : (NIn ε T u x).toBlocks₁₂ = (M * Z) * Zᵀ := by
        rw [NIn_toBlocks₁₂, hsuf]
      rw [qmiSchur_def, h11, h12, hP₂_eq]
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose]
      have h1 : M * Z * (Zᵀ * Mᵀ) = M * P₂ * Mᵀ := by
        change M * Z * (Zᵀ * Mᵀ) = M * (Z * Zᵀ) * Mᵀ
        simp only [Matrix.mul_assoc]
      have h2 : M * Z * Zᵀ * P₂⁻¹ * (Z * (Zᵀ * Mᵀ)) = M * P₂ * Mᵀ := by
        calc M * Z * Zᵀ * P₂⁻¹ * (Z * (Zᵀ * Mᵀ))
            = M * ((P₂ * P₂⁻¹) * P₂) * Mᵀ := by
                change M * Z * Zᵀ * P₂⁻¹ * (Z * (Zᵀ * Mᵀ)) =
                  M * ((Z * Zᵀ * P₂⁻¹) * (Z * Zᵀ)) * Mᵀ
                simp only [Matrix.mul_assoc]
          _ = M * P₂ * Mᵀ := by rw [hP₂_inv, Matrix.one_mul]
      rw [h1, h2]
      abel
    have hQ : (qmiSchur (NIn ε T u x)).PosSemidef := by
      rw [hQ_eq]
      exact (Matrix.PosSemidef.one).smul (sq_nonneg ε)
    obtain ⟨_, hrad_qmi⟩ := qmiSet_chebRadius_eq (NIn_isSymm ε T u x) hP₂ hQ
    have hP₂_sing : (NIn ε T u x).toBlocks₂₂.singularValue (Fintype.card (n ⊕ m) - 1) =
        sigmaD u x ^ 2 := by
      rw [NIn_toBlocks₂₂, singularValue_neg_eq, singularValue_mul_transpose_self_eq_sq hrank,
        sigmaD_def, Fintype.card_sum]
    have hrad_val : chebRadius (qmiSet (NIn ε T u x)) = ε / sigmaD u x := by
      rw [hrad_qmi, hQ_eq, hP₂_sing, spectralNorm_smul_one_eq, abs_of_nonneg (sq_nonneg ε)]
      rw [← div_pow, Real.sqrt_sq (div_nonneg hε hpos.le)]
    have hbdd_cons := (consistentSystems_isBounded_iff_sigmaD_pos hε hmem_cons).mpr hpos
    have hbdd_fc : Bornology.IsBounded
        ((fun p : Matrix n n ℝ × Matrix n m ℝ ↦ Matrix.fromCols p.1 p.2) ''
          consistentSystems ε T u x) := by
      rw [isBounded_matrix_iff_spectralNorm]
      rw [isBounded_pair_iff_pairSpectralNorm] at hbdd_cons
      obtain ⟨R, hR⟩ := hbdd_cons
      exact ⟨R, Set.forall_mem_image.mpr fun p hp ↦ by
        simpa only [pairSpectralNorm_def] using hR p hp⟩
    have hsub : Matrix.transpose '' qmiSet (NIn ε T u x) ⊆
        (fun p : Matrix n n ℝ × Matrix n m ℝ ↦ Matrix.fromCols p.1 p.2) ''
          consistentSystems ε T u x := by
      rintro _ ⟨Z, hZ, rfl⟩
      let p := (fromColsLinearEquiv n m).symm Zᵀ
      have hp_fc : Matrix.fromCols p.1 p.2 = Zᵀ := by
        rw [← fromColsLinearEquiv_apply]
        exact (fromColsLinearEquiv n m).apply_symm_apply Zᵀ
      refine ⟨p, ?_, hp_fc⟩
      refine mem_consistentSystems_of_transpose_mem_qmiSet_NIn hε ?_
      change (Matrix.fromCols p.1 p.2)ᵀ ∈ qmiSet (NIn ε T u x)
      rwa [hp_fc, Matrix.transpose_transpose]
    rw [sysChebRadius_def]
    calc ε / sigmaD u x
        = chebRadius (qmiSet (NIn ε T u x)) := hrad_val.symm
      _ = chebRadius (Matrix.transpose '' qmiSet (NIn ε T u x)) :=
          (chebRadius_transpose_image _).symm
      _ ≤ chebRadius ((fun p : Matrix n n ℝ × Matrix n m ℝ ↦ Matrix.fromCols p.1 p.2) ''
            consistentSystems ε T u x) :=
          chebRadius_le_of_subset_isBounded hsub hbdd_fc
  · left
    exact fun hbdd ↦ hpos ((consistentSystems_isBounded_iff_sigmaD_pos hε hmem_cons).mp hbdd)

end NoisyRadLower

end Papers.arxiv_2607_00844
