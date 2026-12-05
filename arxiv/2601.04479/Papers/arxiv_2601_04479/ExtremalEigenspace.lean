module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ren-Cang Li, "Approximations of extremal
   eigenspace and orthonormal polar factor", arXiv:2601.04479, https://arxiv.org/abs/2601.04479,
   DOI: https://doi.org/10.1016/j.laa.2026.01.021. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.StiefelPrincipalAngles
public import PaperLib.Analysis.Matrix.UnitaryStiefel
public import TauCeti.Analysis.InnerProductSpace.PointSpectrum

import PaperLib.Analysis.Matrix.EigenspaceTracePerturbation
import TauCeti.Analysis.InnerProductSpace.KyFan

/-!
# Extremal Eigenspace Approximation and Rayleigh–Ritz Residual Bounds

Formalization of Section 3 (`\label{sec:eigenspace}`, lines 347–441) of Ren-Cang Li,
*Approximations of Extremal Eigenspace and Orthonormal Polar Factor*, `arXiv:2601.04479`
(`extreme2arXiv.tex`), inside `namespace Papers.arxiv_2601_04479`:

1. **Top-`k` invariant eigenspace carrier (`Papers.arxiv_2601_04479.IsTopEigenspace`)**:
   characterizes subspaces `U ≤ EuclideanSpace 𝕜 m` spanned by the leading `k` orthonormal
   eigenvectors of a Hermitian matrix `H : Matrix m m 𝕜` ordered by `hH.eigenvalues₀`, together
   with Stiefel frame existence (`Papers.arxiv_2601_04479.exists_isTopEigenspace`),
   `H`-invariance, dimension `k`, exact compression trace `∑_{i < k} λᵢ(H)` (both real part and in
   `𝕜`), Ky Fan trace maximization
   (`Papers.arxiv_2601_04479.isGreatest_re_trace_isUnitaryCols`), Rayleigh lower bound,
   uniqueness under positive spectral gap `λ_k(H) < λ_{k - 1}(H)`, and equivalences with
   `Module.End.pointSpectralSubspace` and invariant-Rayleigh subspaces.
2. **Extremal eigenspace error and Rayleigh–Ritz residual bounds**:
   the two-sided Frobenius canonical-angle and trace-suboptimality chain
   `‖H P - P (Pᴴ H P)‖_F / (λ₀(H) - λ_{n - 1}(H)) ≤ ‖sin Θ(ℛ(P), ℛ(P_*))‖_F` and
   `‖sin Θ(ℛ(P), ℛ(P_*))‖_F ≤ √(η / (λ_{k - 1}(H) - λ_k(H)))`
   (`Papers.arxiv_2601_04479.ritzResidual_le_sinPrincipalAngleDiag_le_sqrt_trace_sub`), paired
   with automatic positivity of the spectral spread `λ₀(H) - λ_{n - 1}(H)` and real nonnegativity
   of `η`.
3. **General `H`-invariant subspace residual bounds**:
   both the unconditional multiplicative bound and the positive-spread divided bound for the left
   inequality when `ℛ(P_*)` is any `k`-dimensional `H`-invariant subspace without assuming top-`k`
   ordering or `λ_{k - 1}(H) > λ_k(H)`.
4. **Intended-domain complex `3 × 3`, `k = 2` non-vacuity witness**:
   a non-diagonal complex Hermitian matrix `H : Matrix (Fin 3) (Fin 3) ℂ` with `(H 0 1).im ≠ 0`
   and distinct Stiefel frames `P, P_* ∈ St(2, 3)` satisfying every hypothesis of the extremal
   eigenspace bound with strictly positive Rayleigh–Ritz residual.

## Main declarations

- **Top-`k` invariant eigenspaces & Ky Fan variational API**:
  `Papers.arxiv_2601_04479.IsTopEigenspace`, `Papers.arxiv_2601_04479.isTopEigenspace_def`,
  `Papers.arxiv_2601_04479.isTopEigenspace_iff`,
  `Papers.arxiv_2601_04479.exists_isTopEigenspace`,
  `Papers.arxiv_2601_04479.IsTopEigenspace.mem_invtSubmodule`,
  `Papers.arxiv_2601_04479.IsTopEigenspace.finrank_eq`,
  `Papers.arxiv_2601_04479.IsTopEigenspace.re_trace_eq_sum_eigenvalues₀`,
  `Papers.arxiv_2601_04479.trace_conjTranspose_mul_mul_eq_ofReal_re`,
  `Papers.arxiv_2601_04479.IsTopEigenspace.trace_eq_sum_eigenvalues₀`,
  `Papers.arxiv_2601_04479.trace_conjTranspose_mul_mul_sub_eq_ofReal_re`,
  `Papers.arxiv_2601_04479.IsTopEigenspace.re_trace_le`,
  `Papers.arxiv_2601_04479.IsTopEigenspace.re_trace_sub_nonneg`,
  `Papers.arxiv_2601_04479.isGreatest_re_trace_isUnitaryCols`,
  `Papers.arxiv_2601_04479.IsTopEigenspace.unique_of_eigenvalues₀_lt`,
  `Papers.arxiv_2601_04479.IsTopEigenspace.le_re_inner`,
  `Papers.arxiv_2601_04479.isTopEigenspace_iff_eq_pointSpectralSubspace`,
  `Papers.arxiv_2601_04479.isTopEigenspace_iff_invtSubmodule_and_finrank_and_le_re_inner`.
- **Extremal eigenspace canonical-angle & Ritz-residual bounds**:
  `Papers.arxiv_2601_04479.spectralSpread_pos_of_eigenvalues₀_gap_pos`,
  `Papers.arxiv_2601_04479.ritzResidual_le_spectralSpread_mul_sinPrincipalAngleDiag`,
  `Papers.arxiv_2601_04479.ritzResidual_div_spectralSpread_le_sinPrincipalAngleDiag`,
  `Papers.arxiv_2601_04479.ritzResidual_le_sinPrincipalAngleDiag_le_sqrt_trace_sub`.
- **Complex intended-domain witness (`ℂ^{3×3}`, `n = 3`, `k = 2`)**:
  `Papers.arxiv_2601_04479.extremal_eigenspace_complex_fin_three_witness`.

## Source correspondence

- `extreme2arXiv.tex`, Section 3 (`\label{sec:eigenspace}`,
  lines 347–441; note Mathlib's `Matrix.IsHermitian.eigenvalues₀` uses `0`-based decreasing indices
  `λ₀(H) ≥ ⋯ ≥ λ_{n - 1}(H)` corresponding to the paper's `1`-based `λ₁(H) ≥ ⋯ ≥ λₙ(H)`):
  - Top-`k` invariant subspace carrier, existence, dimension, invariance, Rayleigh lower bound,
    point-spectral equivalence, and uniqueness under `λ_k(H) - λ_{k + 1}(H) > 0` (lines 356–367):
    `Papers.arxiv_2601_04479.IsTopEigenspace`,
    `Papers.arxiv_2601_04479.exists_isTopEigenspace`,
    `Papers.arxiv_2601_04479.IsTopEigenspace.mem_invtSubmodule`,
    `Papers.arxiv_2601_04479.IsTopEigenspace.finrank_eq`,
    `Papers.arxiv_2601_04479.IsTopEigenspace.re_trace_eq_sum_eigenvalues₀`,
    `Papers.arxiv_2601_04479.IsTopEigenspace.trace_eq_sum_eigenvalues₀`,
    `Papers.arxiv_2601_04479.IsTopEigenspace.le_re_inner`,
    `Papers.arxiv_2601_04479.IsTopEigenspace.unique_of_eigenvalues₀_lt`,
    `Papers.arxiv_2601_04479.isTopEigenspace_iff_eq_pointSpectralSubspace`,
    `Papers.arxiv_2601_04479.isTopEigenspace_iff_invtSubmodule_and_finrank_and_le_re_inner`.
  - Ky Fan trace extremality `η ≥ 0` and real-valuedness of `tr(P_*ᴴ H P_*) - tr(Pᴴ H P)`
    (lines 370, 387, `\cite{fan:1949}`):
    `Papers.arxiv_2601_04479.trace_conjTranspose_mul_mul_eq_ofReal_re`,
    `Papers.arxiv_2601_04479.trace_conjTranspose_mul_mul_sub_eq_ofReal_re`,
    `Papers.arxiv_2601_04479.IsTopEigenspace.re_trace_le`,
    `Papers.arxiv_2601_04479.IsTopEigenspace.re_trace_sub_nonneg`,
    `Papers.arxiv_2601_04479.isGreatest_re_trace_isUnitaryCols`.
  - Theorem 3.1 (`\label{lm:maxtrace-proj}`, lines 365–377, 386–440):
    `Papers.arxiv_2601_04479.spectralSpread_pos_of_eigenvalues₀_gap_pos`,
    `Papers.arxiv_2601_04479.ritzResidual_le_sinPrincipalAngleDiag_le_sqrt_trace_sub`.
  - Footnote 1 (lines 372–374, general `k`-dimensional `H`-invariant subspace):
    `Papers.arxiv_2601_04479.ritzResidual_le_spectralSpread_mul_sinPrincipalAngleDiag`,
    `Papers.arxiv_2601_04479.ritzResidual_div_spectralSpread_le_sinPrincipalAngleDiag`.
  - Intended-domain complex `3 × 3` witness (`n = 3`, `k = 2`):
    `Papers.arxiv_2601_04479.extremal_eigenspace_complex_fin_three_witness`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2601_04479

@[expose] public section

noncomputable section

open Matrix Submodule
open scoped Matrix.Norms.L2Operator InnerProductSpace Matrix

/-! ### 1. Top-`k` Invariant Eigenspaces and Ky Fan Trace Maximization -/

section TopEigenspace

variable {𝕜 m : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]

/-- Predicate asserting that `U` is a top-`k` invariant eigenspace of a Hermitian matrix
`H : Matrix m m 𝕜`: `U` is spanned by the first `k` vectors of an orthonormal eigenbasis `b` of
`H.toEuclideanLin` ordered according to the decreasing eigenvalue list `hH.eigenvalues₀`. -/
def IsTopEigenspace {H : Matrix m m 𝕜} (hH : H.IsHermitian) (k : ℕ)
    (U : Submodule 𝕜 (EuclideanSpace 𝕜 m)) : Prop :=
  ∃ b : OrthonormalBasis (Fin (Fintype.card m)) 𝕜 (EuclideanSpace 𝕜 m),
    (∀ i, H.toEuclideanLin (b i) = (hH.eigenvalues₀ i : 𝕜) • b i) ∧
    U = b.spanIndices (↑(Finset.univ.filter fun i : Fin (Fintype.card m) ↦ (i : ℕ) < k) :
      Set (Fin (Fintype.card m)))

/-- Definitional expansion of `Papers.arxiv_2601_04479.IsTopEigenspace`. -/
theorem isTopEigenspace_def {H : Matrix m m 𝕜} (hH : H.IsHermitian) (k : ℕ)
    (U : Submodule 𝕜 (EuclideanSpace 𝕜 m)) :
    IsTopEigenspace hH k U =
      ∃ b : OrthonormalBasis (Fin (Fintype.card m)) 𝕜 (EuclideanSpace 𝕜 m),
        (∀ i, H.toEuclideanLin (b i) = (hH.eigenvalues₀ i : 𝕜) • b i) ∧
        U = b.spanIndices (↑(Finset.univ.filter fun i : Fin (Fintype.card m) ↦ (i : ℕ) < k) :
          Set (Fin (Fintype.card m))) := rfl

@[simp, grind =]
theorem isTopEigenspace_iff {H : Matrix m m 𝕜} {hH : H.IsHermitian} {k : ℕ}
    {U : Submodule 𝕜 (EuclideanSpace 𝕜 m)} :
    IsTopEigenspace hH k U ↔
      ∃ b : OrthonormalBasis (Fin (Fintype.card m)) 𝕜 (EuclideanSpace 𝕜 m),
        (∀ i, H.toEuclideanLin (b i) = (hH.eigenvalues₀ i : 𝕜) • b i) ∧
        U = b.spanIndices (↑(Finset.univ.filter fun i : Fin (Fintype.card m) ↦ (i : ℕ) < k) :
          Set (Fin (Fintype.card m))) := Iff.rfl

omit [DecidableEq m] in
private lemma exists_isUnitaryCols_range_eq_spanIndices
    (b : OrthonormalBasis (Fin (Fintype.card m)) 𝕜 (EuclideanSpace 𝕜 m)) {k : ℕ}
    (hkm : k ≤ Fintype.card m) :
    ∃ P : Matrix m (Fin k) 𝕜,
      P.IsUnitaryCols ∧
      LinearMap.range P.toEuclideanLin =
        b.spanIndices (↑(Finset.univ.filter fun i : Fin (Fintype.card m) ↦ (i : ℕ) < k) :
          Set (Fin (Fintype.card m))) := by
  let P : Matrix m (Fin k) 𝕜 := Matrix.of fun r (j : Fin k) ↦ (b ⟨j.1, j.2.trans_le hkm⟩).ofLp r
  have hcol (j : Fin k) :
      P.toEuclideanLin (EuclideanSpace.single j 1) = b ⟨j.1, j.2.trans_le hkm⟩ := by
    ext r
    change (P *ᵥ (EuclideanSpace.single j (1 : 𝕜)).ofLp) r = _
    simp [P, PiLp.ofLp_single, Matrix.mulVec_single]
  have hP_mem : P.IsUnitaryCols := by
    rw [isUnitaryCols_iff]
    ext j₁ j₂
    have horth := orthonormal_iff_ite.mp b.orthonormal
      ⟨j₁.1, j₁.2.trans_le hkm⟩ ⟨j₂.1, j₂.2.trans_le hkm⟩
    rw [PiLp.inner_apply] at horth
    simp only [P, Matrix.mul_apply, conjTranspose_apply, of_apply, Matrix.one_apply,
      Fin.ext_iff] at horth ⊢
    rw [← horth]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [RCLike.inner_apply, starRingEnd_apply, mul_comm]
  refine ⟨P, hP_mem, ?_⟩
  rw [← span_cols_eq_range_toEuclideanLin P, b.spanIndices_eq_span]
  congr 1
  ext x
  simp only [Set.mem_range, Set.mem_image, Finset.mem_coe, Finset.mem_filter,
    Finset.mem_univ, true_and, hcol]
  exact ⟨fun ⟨j, hj⟩ ↦ ⟨⟨j.1, j.2.trans_le hkm⟩, j.2, hj⟩,
    fun ⟨i, hik, hx⟩ ↦ ⟨⟨i.1, hik⟩, hx⟩⟩

/-- Every Hermitian matrix `H : Matrix m m 𝕜` admits an orthonormal Stiefel frame
`P_star : Matrix m (Fin k) 𝕜` with `P_star.IsUnitaryCols` (whenever `k ≤ Fintype.card m`) whose
Euclidean column space is a top-`k` eigenspace of `H`. -/
theorem exists_isTopEigenspace {H : Matrix m m 𝕜} (hH : H.IsHermitian) {k : ℕ}
    (hkm : k ≤ Fintype.card m) :
    ∃ P_star : Matrix m (Fin k) 𝕜,
      P_star.IsUnitaryCols ∧ IsTopEigenspace hH k (LinearMap.range P_star.toEuclideanLin) := by
  let hT := isSymmetric_toEuclideanLin_iff.mpr hH
  let b := hT.eigenvectorBasis finrank_euclideanSpace
  obtain ⟨P_star, hP_star, hrange⟩ := exists_isUnitaryCols_range_eq_spanIndices b hkm
  exact ⟨P_star, hP_star, b, fun i ↦ hT.apply_eigenvectorBasis finrank_euclideanSpace i, hrange⟩

/-- Every top-`k` eigenspace of a Hermitian matrix `H` is invariant under `H.toEuclideanLin`. -/
theorem IsTopEigenspace.mem_invtSubmodule {H : Matrix m m 𝕜} {hH : H.IsHermitian}
    {k : ℕ} {U : Submodule 𝕜 (EuclideanSpace 𝕜 m)} (htop : IsTopEigenspace hH k U) :
    U ∈ Module.End.invtSubmodule H.toEuclideanLin := by
  obtain ⟨b, hb, rfl⟩ := htop
  rw [Module.End.mem_invtSubmodule, b.spanIndices_eq_span, Submodule.span_le]
  rintro _ ⟨i, hi, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, hb i]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)

/-- For `k ≤ Fintype.card m`, any top-`k` eigenspace `U` of `H` has dimension `k`. -/
theorem IsTopEigenspace.finrank_eq {H : Matrix m m 𝕜} {hH : H.IsHermitian} {k : ℕ}
    {U : Submodule 𝕜 (EuclideanSpace 𝕜 m)} (htop : IsTopEigenspace hH k U)
    (hkm : k ≤ Fintype.card m) :
    Module.finrank 𝕜 U = k := by
  obtain ⟨b, _, rfl⟩ := htop
  rw [b.finrank_spanIndices, Fin.card_filter_val_lt]
  omega

/-- If `P_star : Matrix m (Fin k) 𝕜` satisfies `P_star.IsUnitaryCols` (`k ≤ Fintype.card m`) and
spans a top-`k` eigenspace of `H`, the real part of `(P_starᴴ * H * P_star).trace` equals the sum
of the `k` largest eigenvalues of `H`. -/
theorem IsTopEigenspace.re_trace_eq_sum_eigenvalues₀ {H : Matrix m m 𝕜}
    {hH : H.IsHermitian} {k : ℕ} {P_star : Matrix m (Fin k) 𝕜}
    (htop : IsTopEigenspace hH k (LinearMap.range P_star.toEuclideanLin))
    (hP_star : P_star.IsUnitaryCols) (hkm : k ≤ Fintype.card m) :
    RCLike.re (P_starᴴ * H * P_star).trace =
      ∑ i : Fin k, hH.eigenvalues₀ ⟨i, i.2.trans_le hkm⟩ := by
  obtain ⟨b, hb, hU⟩ := htop
  exact hH.re_trace_conjTranspose_mul_mul_eq_sum_eigenvalues₀ hkm hP_star hb hU

omit [DecidableEq m] in
/-- For any Hermitian matrix `H : Matrix m m 𝕜` and frame `P : Matrix m n 𝕜`, the trace
`(Pᴴ * H * P).trace` has zero imaginary part and therefore equals its real part coerced back into
`𝕜`. -/
theorem trace_conjTranspose_mul_mul_eq_ofReal_re {n : Type*} [Fintype n]
    {H : Matrix m m 𝕜} (hH : H.IsHermitian) (P : Matrix m n 𝕜) :
    (Pᴴ * H * P).trace = ((RCLike.re (Pᴴ * H * P).trace : ℝ) : 𝕜) := by
  apply RCLike.ext
  · simp
  · simp [hH.im_trace_conjTranspose_mul_mul_eq_zero]

/-- If `P_star : Matrix m (Fin k) 𝕜` satisfies `P_star.IsUnitaryCols` (`k ≤ Fintype.card m`) and
spans a top-`k` eigenspace of `H`, then `(P_starᴴ * H * P_star).trace` equals the sum of the `k`
largest eigenvalues of `H` coerced into `𝕜`. -/
theorem IsTopEigenspace.trace_eq_sum_eigenvalues₀ {H : Matrix m m 𝕜}
    {hH : H.IsHermitian} {k : ℕ} {P_star : Matrix m (Fin k) 𝕜}
    (htop : IsTopEigenspace hH k (LinearMap.range P_star.toEuclideanLin))
    (hP_star : P_star.IsUnitaryCols) (hkm : k ≤ Fintype.card m) :
    (P_starᴴ * H * P_star).trace =
      ∑ i : Fin k, (hH.eigenvalues₀ ⟨i, i.2.trans_le hkm⟩ : 𝕜) := by
  rw [trace_conjTranspose_mul_mul_eq_ofReal_re hH P_star,
    htop.re_trace_eq_sum_eigenvalues₀ hP_star hkm, RCLike.ofReal_sum]

omit [DecidableEq m] in
/-- For any Hermitian matrix `H : Matrix m m 𝕜` and frames `P_star` and `P`, the trace difference
`(P_starᴴ * H * P_star).trace - (Pᴴ * H * P).trace` has zero imaginary part and therefore equals
its real part coerced back into `𝕜`. -/
theorem trace_conjTranspose_mul_mul_sub_eq_ofReal_re {n₁ n₂ : Type*} [Fintype n₁]
    [Fintype n₂] {H : Matrix m m 𝕜} (hH : H.IsHermitian) (P_star : Matrix m n₁ 𝕜)
    (P : Matrix m n₂ 𝕜) :
    (P_starᴴ * H * P_star).trace - (Pᴴ * H * P).trace =
      ((RCLike.re ((P_starᴴ * H * P_star).trace - (Pᴴ * H * P).trace) : ℝ) : 𝕜) := by
  apply RCLike.ext
  · simp
  · simp [hH.im_trace_conjTranspose_mul_mul_eq_zero]

/-- **Ky Fan trace maximization** for top-`k` eigenspaces: for frames `P, P_star` with
`P.IsUnitaryCols` and `P_star.IsUnitaryCols` where `P_star` spans a top-`k` eigenspace of `H`,
`RCLike.re (Pᴴ * H * P).trace ≤ RCLike.re (P_starᴴ * H * P_star).trace`. -/
theorem IsTopEigenspace.re_trace_le {H : Matrix m m 𝕜} {hH : H.IsHermitian} {k : ℕ}
    {P P_star : Matrix m (Fin k) 𝕜}
    (htop : IsTopEigenspace hH k (LinearMap.range P_star.toEuclideanLin))
    (hP_star : P_star.IsUnitaryCols) (hP : P.IsUnitaryCols) :
    RCLike.re (Pᴴ * H * P).trace ≤ RCLike.re (P_starᴴ * H * P_star).trace := by
  have hkm : k ≤ Fintype.card m := by
    simpa only [Fintype.card_fin] using hP_star.card_le
  rw [htop.re_trace_eq_sum_eigenvalues₀ hP_star hkm]
  let e := EuclideanSpace.basisFun (Fin k) 𝕜
  let w : Fin k → EuclideanSpace 𝕜 m := fun j ↦ P.toEuclideanLin (e j)
  have hw : Orthonormal 𝕜 w := by
    simpa only [w, e, EuclideanSpace.basisFun_apply] using hP.orthonormal_cols
  have htr : RCLike.re (Pᴴ * H * P).trace =
      ∑ j : Fin k, RCLike.re ⟪H.toEuclideanLin (w j), w j⟫_𝕜 := by
    have h1 (M : Matrix (Fin k) (Fin k) 𝕜) (j : Fin k) :
        M j j = ⟪e j, M.toEuclideanLin (e j)⟫_𝕜 := by
      rw [EuclideanSpace.basisFun_inner]
      simp [e, EuclideanSpace.basisFun_apply, toEuclideanLin, Matrix.mulVec_single]
    change RCLike.re (∑ j : Fin k, (Pᴴ * H * P) j j) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [h1 (Pᴴ * H * P) j, ← P.inner_toEuclideanLin_toEuclideanLin H (e j), inner_re_symm]
  rw [htr]
  have hfan := (isSymmetric_toEuclideanLin_iff.mpr hH).sum_re_inner_apply_self_le_sum_eigenvalues
    finrank_euclideanSpace hw
  refine hfan.trans_eq ?_
  have hfilt : (Finset.univ.filter fun j : Fin (Fintype.card m) ↦ (j : ℕ) < Fintype.card (Fin k)) =
      Finset.univ.map ⟨fun i : Fin k ↦ ⟨i.1, i.2.trans_le hkm⟩,
        fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩ := by
    ext j
    simp only [Fintype.card_fin, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    exact ⟨fun hj ↦ ⟨⟨j.1, hj⟩, rfl⟩, fun ⟨i, hi⟩ ↦ hi ▸ i.2⟩
  rw [hfilt, Finset.sum_map]
  rfl

/-- Nonnegativity of the Rayleigh–Ritz trace gap `η = re(tr(P_*ᴴ H P_*) - tr(Pᴴ H P))` whenever
`P_*` spans a top-`k` eigenspace of `H` and both `P` and `P_*` satisfy `IsUnitaryCols`. -/
theorem IsTopEigenspace.re_trace_sub_nonneg {H : Matrix m m 𝕜} {hH : H.IsHermitian}
    {k : ℕ} {P P_star : Matrix m (Fin k) 𝕜}
    (htop : IsTopEigenspace hH k (LinearMap.range P_star.toEuclideanLin))
    (hP_star : P_star.IsUnitaryCols) (hP : P.IsUnitaryCols) :
    0 ≤ RCLike.re ((P_starᴴ * H * P_star).trace - (Pᴴ * H * P).trace) := by
  rw [map_sub, sub_nonneg]
  exact htop.re_trace_le hP_star hP

/-- **Ky Fan trace maximization principle**: for a Hermitian matrix `H : Matrix m m 𝕜` and
`k ≤ Fintype.card m`, the maximum of `RCLike.re (Pᴴ * H * P).trace` over
`{P : Matrix m (Fin k) 𝕜 | P.IsUnitaryCols}` is `∑ i : Fin k, hH.eigenvalues₀ ⟨i, ...⟩`,
attained at any top-`k` eigenspace frame. -/
theorem isGreatest_re_trace_isUnitaryCols {H : Matrix m m 𝕜} (hH : H.IsHermitian)
    {k : ℕ} (hkm : k ≤ Fintype.card m) :
    IsGreatest
      ((fun P : Matrix m (Fin k) 𝕜 ↦ RCLike.re (Pᴴ * H * P).trace) ''
        {P : Matrix m (Fin k) 𝕜 | P.IsUnitaryCols})
      (∑ i : Fin k, hH.eigenvalues₀ ⟨i, i.2.trans_le hkm⟩) := by
  obtain ⟨P_star, hP_star, htop⟩ := exists_isTopEigenspace hH hkm
  refine ⟨⟨P_star, hP_star, htop.re_trace_eq_sum_eigenvalues₀ hP_star hkm⟩, ?_⟩
  rintro _ ⟨P, hP, rfl⟩
  exact (htop.re_trace_le hP_star hP).trans_eq (htop.re_trace_eq_sum_eigenvalues₀ hP_star hkm)

/-- **Uniqueness of the top-`k` eigenspace under a positive spectral gap**: when `0 < k < |m|` and
`λ_k(H) < λ_{k - 1}(H)`, any two top-`k` eigenspaces `U₁` and `U₂` of `H` coincide. -/
theorem IsTopEigenspace.unique_of_eigenvalues₀_lt {H : Matrix m m 𝕜}
    {hH : H.IsHermitian} {k : ℕ} {U₁ U₂ : Submodule 𝕜 (EuclideanSpace 𝕜 m)}
    (h₁ : IsTopEigenspace hH k U₁) (h₂ : IsTopEigenspace hH k U₂)
    (hk : 0 < k) (hkm : k < Fintype.card m)
    (hgap : hH.eigenvalues₀ ⟨k, hkm⟩ < hH.eigenvalues₀ ⟨k - 1, by omega⟩) :
    U₁ = U₂ := by
  obtain ⟨b₁, hb₁, hU₁⟩ := h₁
  obtain ⟨b₂, hb₂, hU₂⟩ := h₂
  obtain ⟨P₁, hP₁, hr₁⟩ := exists_isUnitaryCols_range_eq_spanIndices b₁ hkm.le
  obtain ⟨P₂, hP₂, hr₂⟩ := exists_isUnitaryCols_range_eq_spanIndices b₂ hkm.le
  have htr : RCLike.re ((P₂ᴴ * H * P₂).trace - (P₁ᴴ * H * P₁).trace) = 0 := by
    rw [map_sub, hH.re_trace_conjTranspose_mul_mul_eq_sum_eigenvalues₀ hkm.le hP₂ hb₂ hr₂,
      hH.re_trace_conjTranspose_mul_mul_eq_sum_eigenvalues₀ hkm.le hP₁ hb₁ hr₁, sub_self]
  have hbound := hH.eigenvalues₀_gap_mul_sinThetaFrobenius_sq_le_re_trace_sub hk hkm hP₁ hP₂ hb₂ hr₂
  simp only [htr, hr₁, ← hU₁, hr₂, ← hU₂] at hbound
  have hle : U₁ ≤ U₂ := (U₁.sinThetaFrobenius_eq_zero_iff U₂).mp <|
    sq_eq_zero_iff.mp <| le_antisymm
      (nonpos_of_mul_nonpos_right hbound (sub_pos.mpr hgap)) (sq_nonneg _)
  exact Submodule.eq_of_le_of_finrank_eq hle <| by
    rw [hU₁, hU₂, b₁.finrank_spanIndices, b₂.finrank_spanIndices]

/-- On a top-`k` eigenspace (`0 < k ≤ Fintype.card m`), the quadratic form of `H` is bounded
below by `λ_{k - 1}(H) * ‖x‖ ^ 2`. -/
theorem IsTopEigenspace.le_re_inner {H : Matrix m m 𝕜} {hH : H.IsHermitian}
    {k : ℕ} {U : Submodule 𝕜 (EuclideanSpace 𝕜 m)} (htop : IsTopEigenspace hH k U)
    (hk : 0 < k) (hkm : k ≤ Fintype.card m) {x : EuclideanSpace 𝕜 m} (hx : x ∈ U) :
    hH.eigenvalues₀ ⟨k - 1, by omega⟩ * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, H.toEuclideanLin x⟫_𝕜 := by
  obtain ⟨b, hb, rfl⟩ := htop
  rw [inner_re_symm]
  refine LinearMap.le_re_inner_of_eigenbasis H.toEuclideanLin b hb ?_ hx
  intro i hi
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi
  exact hH.eigenvalues₀_antitone (Fin.mk_le_mk.mpr (by omega))

/-- Under a positive spectral gap `λ_k(H) < λ_{k - 1}(H)` (`0 < k < Fintype.card m`), a
subspace `U` is a top-`k` eigenspace of `H` if and only if it equals the point-spectral subspace
of `H.toEuclideanLin` on `[λ_{k - 1}(H), ∞)`. -/
theorem isTopEigenspace_iff_eq_pointSpectralSubspace {H : Matrix m m 𝕜}
    (hH : H.IsHermitian) {k : ℕ} (hk : 0 < k) (hkm : k < Fintype.card m)
    (hgap : hH.eigenvalues₀ ⟨k, hkm⟩ < hH.eigenvalues₀ ⟨k - 1, by omega⟩)
    (U : Submodule 𝕜 (EuclideanSpace 𝕜 m)) :
    IsTopEigenspace hH k U ↔
      U = Module.End.pointSpectralSubspace H.toEuclideanLin
        (Set.Ici (hH.eigenvalues₀ ⟨k - 1, by omega⟩)) := by
  let hT := isSymmetric_toEuclideanLin_iff.mpr hH
  let b := hT.eigenvectorBasis finrank_euclideanSpace
  have hb : ∀ i, H.toEuclideanLin (b i) = (hH.eigenvalues₀ i : 𝕜) • b i :=
    fun i ↦ hT.apply_eigenvectorBasis finrank_euclideanSpace i
  have hspec :
      Module.End.pointSpectralSubspace H.toEuclideanLin
          (Set.Ici (hH.eigenvalues₀ ⟨k - 1, by omega⟩)) =
        b.spanIndices (↑(Finset.univ.filter fun i : Fin (Fintype.card m) ↦ (i : ℕ) < k) :
          Set (Fin (Fintype.card m))) := by
    rw [hT.pointSpectralSubspace_eq_eigenvectorSpan finrank_euclideanSpace,
      hT.eigenvectorSpan_eq_spanIndices finrank_euclideanSpace]
    congr 1
    ext i
    simp only [Set.mem_ofPred_eq, Set.mem_Ici, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · intro hi
      by_contra hik
      have hle : hH.eigenvalues₀ i ≤ hH.eigenvalues₀ ⟨k, hkm⟩ :=
        hH.eigenvalues₀_antitone (Fin.mk_le_mk.mpr (not_lt.mp hik))
      change hH.eigenvalues₀ ⟨k - 1, by omega⟩ ≤ hH.eigenvalues₀ i at hi
      linarith
    · intro hik
      exact hH.eigenvalues₀_antitone (Fin.mk_le_mk.mpr (by omega))
  have htop_spec :
      IsTopEigenspace hH k
        (Module.End.pointSpectralSubspace H.toEuclideanLin
          (Set.Ici (hH.eigenvalues₀ ⟨k - 1, by omega⟩))) :=
    ⟨b, hb, hspec⟩
  exact ⟨fun hU ↦ hU.unique_of_eigenvalues₀_lt htop_spec hk hkm hgap,
    fun hU ↦ hU ▸ htop_spec⟩

/-- Under a positive spectral gap `λ_k(H) < λ_{k - 1}(H)` (`0 < k < Fintype.card m`), a
subspace `U` is a top-`k` eigenspace of `H` if and only if `U` is `H`-invariant, has dimension
`k`, and satisfies the Rayleigh lower bound `λ_{k - 1}(H) * ‖x‖ ^ 2 ≤ re ⟪x, H x⟫` on `U`. -/
theorem isTopEigenspace_iff_invtSubmodule_and_finrank_and_le_re_inner
    {H : Matrix m m 𝕜} (hH : H.IsHermitian) {k : ℕ} (hk : 0 < k) (hkm : k < Fintype.card m)
    (hgap : hH.eigenvalues₀ ⟨k, hkm⟩ < hH.eigenvalues₀ ⟨k - 1, by omega⟩)
    (U : Submodule 𝕜 (EuclideanSpace 𝕜 m)) :
    IsTopEigenspace hH k U ↔
      U ∈ Module.End.invtSubmodule H.toEuclideanLin ∧
        Module.finrank 𝕜 U = k ∧
        ∀ x ∈ U, hH.eigenvalues₀ ⟨k - 1, by omega⟩ * ‖x‖ ^ 2 ≤
          RCLike.re ⟪x, H.toEuclideanLin x⟫_𝕜 := by
  refine ⟨fun htop ↦ ⟨htop.mem_invtSubmodule, htop.finrank_eq hkm.le,
    fun x hx ↦ htop.le_re_inner hk hkm.le hx⟩, ?_⟩
  rintro ⟨hinv, hdim, hray⟩
  have hU_inv : ∀ x ∈ U, H.toEuclideanLin x ∈ U := fun x hx ↦ by
    rw [Module.End.mem_invtSubmodule] at hinv
    exact Submodule.mem_comap.mp (hinv hx)
  let hT := isSymmetric_toEuclideanLin_iff.mpr hH
  let hB := hT.restrict_invariant hU_inv
  let eb := hB.eigenvectorBasis (rfl : Module.finrank 𝕜 U = Module.finrank 𝕜 U)
  let W := Module.End.pointSpectralSubspace H.toEuclideanLin
    (Set.Ici (hH.eigenvalues₀ ⟨k - 1, by omega⟩))
  have hW_top : IsTopEigenspace hH k W :=
    (isTopEigenspace_iff_eq_pointSpectralSubspace hH hk hkm hgap W).mpr rfl
  have hspec_in :
      Module.End.PointSpectrumIn H.toEuclideanLin U (Set.Ici (hH.eigenvalues₀ ⟨k - 1, by omega⟩)) :=
    Module.End.pointSpectrumIn_Ici_of_le_re_inner_apply_self fun x hx ↦ by
      rw [inner_re_symm]
      exact hray x hx
  have heb_mem (i : Fin (Module.finrank 𝕜 U)) : (eb i : EuclideanSpace 𝕜 m) ∈ W := by
    have heig : H.toEuclideanLin (eb i : EuclideanSpace 𝕜 m) =
        (hB.eigenvalues rfl i : 𝕜) • (eb i : EuclideanSpace 𝕜 m) :=
      congrArg Subtype.val (hB.apply_eigenvectorBasis rfl i)
    have hne : (eb i : EuclideanSpace 𝕜 m) ≠ 0 :=
      mod_cast eb.orthonormal.ne_zero i
    have hμ : hB.eigenvalues rfl i ∈ Set.Ici (hH.eigenvalues₀ ⟨k - 1, by omega⟩) :=
      Module.End.pointSpectrumIn_iff_restrictedPointSpectrum_subset.mp hspec_in
        (Module.End.mem_restrictedPointSpectrum (eb i).2 hne heig)
    exact Module.End.eigenspace_le_pointSpectralSubspace hμ
      (Module.End.mem_eigenspace_iff.mpr heig)
  have hUW : U ≤ W := fun x hx ↦ by
    have hrepr : (⟨x, hx⟩ : U) = ∑ i, eb.repr ⟨x, hx⟩ i • eb i := (eb.sum_repr ⟨x, hx⟩).symm
    have hval : x = ∑ i, eb.repr ⟨x, hx⟩ i • (eb i : EuclideanSpace 𝕜 m) := by
      simpa using congrArg Subtype.val hrepr
    rw [hval]
    exact Submodule.sum_mem W fun i _ ↦ Submodule.smul_mem W _ (heb_mem i)
  have hUW_eq : U = W :=
    Submodule.eq_of_le_of_finrank_eq hUW (hdim.trans (hW_top.finrank_eq hkm.le).symm)
  exact (isTopEigenspace_iff_eq_pointSpectralSubspace hH hk hkm hgap U).mpr hUW_eq

end TopEigenspace

/-! ### 2. Extremal Eigenspace Error and General Invariant-Subspace Residual Bounds -/

section ExtremalEigenspaceBounds

/-- Under `0 < k < n` and a positive `k`-th spectral gap `0 < λ_{k - 1}(H) - λ_k(H)`, the total
spectral spread `λ₀(H) - λ_{n - 1}(H)` of a Hermitian matrix `H : Matrix (Fin n) (Fin n) ℂ` is
strictly positive. -/
theorem spectralSpread_pos_of_eigenvalues₀_gap_pos {n k : ℕ} (hk : 0 < k)
    (hkn : k < n) {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHermitian)
    (hgap : 0 < hH.eigenvalues₀ ⟨k - 1, by rw [Fintype.card_fin]; omega⟩ -
      hH.eigenvalues₀ ⟨k, by rw [Fintype.card_fin]; omega⟩) :
    0 < hH.eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; omega⟩ -
      hH.eigenvalues₀ ⟨n - 1, by rw [Fintype.card_fin]; omega⟩ := by
  have hhi : hH.eigenvalues₀ ⟨k - 1, by rw [Fintype.card_fin]; omega⟩ ≤
      hH.eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; omega⟩ :=
    hH.eigenvalues₀_antitone (Fin.mk_le_mk.mpr (Nat.zero_le _))
  have hlo : hH.eigenvalues₀ ⟨n - 1, by rw [Fintype.card_fin]; omega⟩ ≤
      hH.eigenvalues₀ ⟨k, by rw [Fintype.card_fin]; omega⟩ :=
    hH.eigenvalues₀_antitone (Fin.mk_le_mk.mpr (by omega))
  linarith

/-- **Unconditional Rayleigh–Ritz residual bound for any `H`-invariant Stiefel subspace**: for
`0 < n`, `H : Matrix (Fin n) (Fin n) ℂ` Hermitian, and `P, P_star : Matrix (Fin n) (Fin k) ℂ`
with `P.IsUnitaryCols`, `P_star.IsUnitaryCols`, and `LinearMap.range P_star.toEuclideanLin`
invariant under `H.toEuclideanLin`,
`‖H P - P (Pᴴ H P)‖_F ≤ (λ₀(H) - λ_{n - 1}(H)) ‖sin Θ(ℛ(P), ℛ(P_*))‖_F`. -/
theorem ritzResidual_le_spectralSpread_mul_sinPrincipalAngleDiag {n k : ℕ} (hn : 0 < n)
    {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHermitian) {P P_star : Matrix (Fin n) (Fin k) ℂ}
    (hP : P.IsUnitaryCols) (hP_star : P_star.IsUnitaryCols)
    (hinv : LinearMap.range P_star.toEuclideanLin ∈ Module.End.invtSubmodule H.toEuclideanLin) :
    (H * P - P * (Pᴴ * H * P)).matrixFrobNorm ≤
      (hH.eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; exact hn⟩ -
        hH.eigenvalues₀ ⟨n - 1, by rw [Fintype.card_fin]; omega⟩) *
      ((LinearMap.range P.toEuclideanLin).sinPrincipalAngleDiag k
        (LinearMap.range P_star.toEuclideanLin)).matrixFrobNorm := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hdim_le : Module.finrank ℂ (LinearMap.range P.toEuclideanLin) ≤ k := by
    rw [hP.finrank_range_toEuclideanLin, Fintype.card_fin]
  rw [Submodule.matrixFrobNorm_sinPrincipalAngleDiag_eq_sinThetaFrobenius hdim_le]
  have hlast : (⟨Fintype.card (Fin n) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ :
      Fin (Fintype.card (Fin n))) = ⟨n - 1, by rw [Fintype.card_fin]; omega⟩ := by
    ext; simp [Fintype.card_fin]
  simpa only [Fintype.card_fin, hlast] using
    hH.matrixFrobNorm_ritzResidual_le_spectralSpread_mul_sinThetaFrobenius hP hP_star hinv

/-- **Divided Rayleigh–Ritz residual bound for any `H`-invariant Stiefel subspace**: for `0 < n`,
`H : Matrix (Fin n) (Fin n) ℂ` Hermitian with positive spectral spread
`0 < λ₀(H) - λ_{n - 1}(H)`, and `P, P_star : Matrix (Fin n) (Fin k) ℂ` with `P.IsUnitaryCols`,
`P_star.IsUnitaryCols`, and `LinearMap.range P_star.toEuclideanLin` invariant under
`H.toEuclideanLin`,
`‖H P - P (Pᴴ H P)‖_F / (λ₀(H) - λ_{n - 1}(H)) ≤ ‖sin Θ(ℛ(P), ℛ(P_*))‖_F`. -/
theorem ritzResidual_div_spectralSpread_le_sinPrincipalAngleDiag {n k : ℕ} (hn : 0 < n)
    {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHermitian) {P P_star : Matrix (Fin n) (Fin k) ℂ}
    (hP : P.IsUnitaryCols) (hP_star : P_star.IsUnitaryCols)
    (hinv : LinearMap.range P_star.toEuclideanLin ∈ Module.End.invtSubmodule H.toEuclideanLin)
    (hspread : 0 < hH.eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; exact hn⟩ -
      hH.eigenvalues₀ ⟨n - 1, by rw [Fintype.card_fin]; omega⟩) :
    (H * P - P * (Pᴴ * H * P)).matrixFrobNorm /
        (hH.eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; exact hn⟩ -
          hH.eigenvalues₀ ⟨n - 1, by rw [Fintype.card_fin]; omega⟩) ≤
      ((LinearMap.range P.toEuclideanLin).sinPrincipalAngleDiag k
        (LinearMap.range P_star.toEuclideanLin)).matrixFrobNorm := by
  rw [div_le_iff₀ hspread, mul_comm]
  exact ritzResidual_le_spectralSpread_mul_sinPrincipalAngleDiag hn hH hP hP_star hinv

/-- **Two-sided Frobenius canonical-angle and Rayleigh–Ritz residual bound for top-`k`
eigenspaces.**
Let `0 < k < n`, let `H : Matrix (Fin n) (Fin n) ℂ` be Hermitian with positive spectral gap
`0 < λ_{k - 1}(H) - λ_k(H)`, let `P_star : Matrix (Fin n) (Fin k) ℂ` satisfy
`P_star.IsUnitaryCols` and span the top-`k` eigenspace of `H`, and let
`P : Matrix (Fin n) (Fin k) ℂ` satisfy `P.IsUnitaryCols`. With
`η = re(tr(P_starᴴ H P_star) - tr(Pᴴ H P))` and `ε = √(η / (λ_{k - 1}(H) - λ_k(H)))`,
`‖H P - P (Pᴴ H P)‖_F / (λ₀(H) - λ_{n - 1}(H)) ≤ ‖sin Θ(ℛ(P), ℛ(P_star))‖_F ≤ ε`. -/
theorem ritzResidual_le_sinPrincipalAngleDiag_le_sqrt_trace_sub
    {n k : ℕ} (hk : 0 < k) (hkn : k < n)
    {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHermitian)
    {P_star : Matrix (Fin n) (Fin k) ℂ}
    (hP_star : P_star.IsUnitaryCols)
    (htop : IsTopEigenspace hH k (LinearMap.range P_star.toEuclideanLin))
    (hgap : 0 < hH.eigenvalues₀ ⟨k - 1, by rw [Fintype.card_fin]; omega⟩ -
      hH.eigenvalues₀ ⟨k, by rw [Fintype.card_fin]; omega⟩)
    {P : Matrix (Fin n) (Fin k) ℂ} (hP : P.IsUnitaryCols) :
    let η : ℝ := RCLike.re ((P_starᴴ * H * P_star).trace - (Pᴴ * H * P).trace)
    let ε : ℝ := Real.sqrt (η / (hH.eigenvalues₀ ⟨k - 1, by rw [Fintype.card_fin]; omega⟩ -
      hH.eigenvalues₀ ⟨k, by rw [Fintype.card_fin]; omega⟩))
    (H * P - P * (Pᴴ * H * P)).matrixFrobNorm /
        (hH.eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; omega⟩ -
          hH.eigenvalues₀ ⟨n - 1, by rw [Fintype.card_fin]; omega⟩) ≤
      ((LinearMap.range P.toEuclideanLin).sinPrincipalAngleDiag k
        (LinearMap.range P_star.toEuclideanLin)).matrixFrobNorm ∧
    ((LinearMap.range P.toEuclideanLin).sinPrincipalAngleDiag k
      (LinearMap.range P_star.toEuclideanLin)).matrixFrobNorm ≤ ε := by
  dsimp only
  refine ⟨ritzResidual_div_spectralSpread_le_sinPrincipalAngleDiag (hk.trans hkn) hH hP hP_star
      htop.mem_invtSubmodule (spectralSpread_pos_of_eigenvalues₀_gap_pos hk hkn hH hgap), ?_⟩
  have hdim : Module.finrank ℂ (LinearMap.range P.toEuclideanLin) ≤ k := by
    rw [hP.finrank_range_toEuclideanLin, Fintype.card_fin]
  rw [Submodule.matrixFrobNorm_sinPrincipalAngleDiag_eq_sinThetaFrobenius hdim]
  obtain ⟨b, hb, hU⟩ := htop
  have hksv := hH.eigenvalues₀_gap_mul_sinThetaFrobenius_sq_le_re_trace_sub hk
    (by rw [Fintype.card_fin]; exact hkn) hP hP_star hb hU
  refine Real.le_sqrt_of_sq_le ((le_div_iff₀ hgap).mpr ?_)
  rwa [mul_comm]

end ExtremalEigenspaceBounds

/-! ### 3. Joint Intended-Domain Complex Non-Vacuity Witness (`ℂ^{3×3}`, `n = 3`, `k = 2`) -/

section ComplexWitness

private def witnessU : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j ↦ match i.1, j.1 with
    | 0, 0 => ((3 / 5 : ℝ) : ℂ)
    | 0, 1 => ((4 / 5 : ℝ) : ℂ) * Complex.I
    | 1, 0 => ((4 / 5 : ℝ) : ℂ) * Complex.I
    | 1, 1 => ((3 / 5 : ℝ) : ℂ)
    | 2, 2 => 1
    | _, _ => 0

private def witnessDiag : Fin 3 → ℝ
  | ⟨0, _⟩ => 50
  | ⟨1, _⟩ => 25
  | ⟨2, _⟩ => 0

private def witnessD : Matrix (Fin 3) (Fin 3) ℂ :=
  diagonal fun i ↦ (witnessDiag i : ℂ)

private def witnessH : Matrix (Fin 3) (Fin 3) ℂ :=
  witnessU * witnessD * witnessUᴴ

private def witnessPStar : Matrix (Fin 3) (Fin 2) ℂ :=
  Matrix.of fun r (j : Fin 2) ↦ witnessU r ⟨j.1, by omega⟩

private def witnessP : Matrix (Fin 3) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ match i.1, j.1 with
    | 0, 0 => ((3 / 5 : ℝ) : ℂ)
    | 2, 0 => ((4 / 5 : ℝ) : ℂ)
    | 1, 1 => 1
    | _, _ => 0

private lemma witnessU_isUnitaryCols : witnessU.IsUnitaryCols := by
  rw [isUnitaryCols_iff]
  ext i j
  fin_cases i <;> fin_cases j
  all_goals
    apply Complex.ext <;>
      simp [-Complex.ofReal_div, witnessU, Matrix.mul_apply, conjTranspose_apply,
        Fin.sum_univ_three]
  all_goals norm_num

private lemma witnessH_eq :
    witnessH = Matrix.of fun i j ↦ match i.1, j.1 with
      | 0, 0 => 34
      | 0, 1 => -12 * Complex.I
      | 1, 0 => 12 * Complex.I
      | 1, 1 => 41
      | _, _ => 0 := by
  have hUD : witnessU * witnessD =
      Matrix.of fun i j ↦ match i.1, j.1 with
        | 0, 0 => 30
        | 0, 1 => 20 * Complex.I
        | 1, 0 => 40 * Complex.I
        | 1, 1 => 15
        | _, _ => 0 := by
    ext i j
    fin_cases i <;> fin_cases j
    all_goals
      apply Complex.ext <;>
        simp [-Complex.ofReal_div, witnessU, witnessD, witnessDiag, mul_diagonal]
    all_goals norm_num
  change witnessU * witnessD * witnessUᴴ = _
  rw [hUD]
  ext i j
  fin_cases i <;> fin_cases j
  all_goals
    apply Complex.ext <;>
      simp [-Complex.ofReal_div, witnessU, Matrix.mul_apply, conjTranspose_apply,
        Fin.sum_univ_three]
  all_goals norm_num

private lemma witnessH_isHermitian : witnessH.IsHermitian := by
  have hD_herm : witnessD.IsHermitian := by
    ext i j
    rcases eq_or_ne i j with rfl | hij
    · simp [witnessD]
    · simp [witnessD, hij, hij.symm]
  rw [IsHermitian]
  simp only [witnessH, conjTranspose_mul, conjTranspose_conjTranspose, hD_herm.eq, Matrix.mul_assoc]

private lemma witnessH_eigen_setup :
    let hH := witnessH_isHermitian
    (0 < hH.eigenvalues₀ ⟨2 - 1, by rw [Fintype.card_fin]; omega⟩ -
      hH.eigenvalues₀ ⟨2, by rw [Fintype.card_fin]; omega⟩) ∧
      witnessPStar.IsUnitaryCols ∧
      IsTopEigenspace hH 2 (LinearMap.range witnessPStar.toEuclideanLin) := by
  let hH := witnessH_isHermitian
  let e3 : Fin (Fintype.card (Fin 3)) ≃ Fin 3 := finCongr (Fintype.card_fin 3)
  let v : Fin (Fintype.card (Fin 3)) → EuclideanSpace ℂ (Fin 3) :=
    fun i ↦ witnessU.toEuclideanLin (EuclideanSpace.single (e3 i) 1)
  have hv_orth : Orthonormal ℂ v :=
    witnessU_isUnitaryCols.orthonormal_cols.comp e3 e3.injective
  let b : OrthonormalBasis (Fin (Fintype.card (Fin 3))) ℂ (EuclideanSpace ℂ (Fin 3)) :=
    OrthonormalBasis.mk hv_orth
      (hv_orth.linearIndependent.span_eq_top_of_card_eq_finrank'
        (by rw [finrank_euclideanSpace, Fintype.card_fin])).ge
  let μ : Fin (Fintype.card (Fin 3)) → ℝ := witnessDiag ∘ e3
  have hμ_anti : Antitone μ := fun i j hij ↦ by
    have hdiag (x : Fin (Fintype.card (Fin 3))) :
        μ x = if x.1 = 0 then 50 else if x.1 = 1 then 25 else 0 := by
      change witnessDiag (e3 x) = _
      have h3 : (e3 x).1 = x.1 := rfl
      rcases x with ⟨x, hx⟩
      have hx3 : x < 3 := by simpa only [Fintype.card_fin] using hx
      have hval : (e3 ⟨x, hx⟩) = ⟨x, hx3⟩ := Fin.ext h3
      rw [hval]
      interval_cases x <;> rfl
    rw [hdiag i, hdiag j]
    have hij' : i.1 ≤ j.1 := hij
    split_ifs <;> first | (norm_num; done) | omega
  have hHU : witnessH * witnessU = witnessU * witnessD := by
    calc witnessH * witnessU = witnessU * witnessD * (witnessUᴴ * witnessU) := by
          simp only [witnessH, Matrix.mul_assoc]
      _ = witnessU * witnessD := by
          rw [isUnitaryCols_iff.mp witnessU_isUnitaryCols, Matrix.mul_one]
  have hb_eig_μ (i : Fin (Fintype.card (Fin 3))) :
      witnessH.toEuclideanLin (b i) = (μ i : ℂ) • b i := by
    have hbi : b i = witnessU.toEuclideanLin (EuclideanSpace.single (e3 i) 1) := by
      simp [b, v]
    have hmul1 := toLpLin_mul (p := 2) (q := 2) (r := 2) witnessH witnessU
    have hmul2 := toLpLin_mul (p := 2) (q := 2) (r := 2) witnessU witnessD
    have hDs : witnessD.toEuclideanLin (EuclideanSpace.single (e3 i) 1) =
        (μ i : ℂ) • EuclideanSpace.single (e3 i) 1 := by
      ext r
      change (witnessD *ᵥ (EuclideanSpace.single (e3 i) (1 : ℂ)).ofLp) r = _
      rcases eq_or_ne r (e3 i) with rfl | hne
      · simp [witnessD, μ, PiLp.ofLp_single, mulVec_diagonal]
      · simp [witnessD, PiLp.ofLp_single, mulVec_diagonal, hne]
    rw [hbi]
    calc witnessH.toEuclideanLin (witnessU.toEuclideanLin (EuclideanSpace.single (e3 i) 1))
        = (witnessH * witnessU).toEuclideanLin (EuclideanSpace.single (e3 i) 1) := by
          rw [hmul1, LinearMap.comp_apply]
      _ = witnessU.toEuclideanLin (witnessD.toEuclideanLin (EuclideanSpace.single (e3 i) 1)) := by
          rw [hHU, hmul2, LinearMap.comp_apply]
      _ = (μ i : ℂ) • witnessU.toEuclideanLin (EuclideanSpace.single (e3 i) 1) := by
          rw [hDs, map_smul]
  have heig_eq : hH.eigenvalues₀ = μ :=
    (isSymmetric_toEuclideanLin_iff.mpr hH).eigenvalues_eq_of_eigenbasis
      finrank_euclideanSpace b hμ_anti hb_eig_μ
  have hb_eig (i : Fin (Fintype.card (Fin 3))) :
      witnessH.toEuclideanLin (b i) = (hH.eigenvalues₀ i : ℂ) • b i := by
    rw [heig_eq]
    exact hb_eig_μ i
  have hP_star_col (j : Fin 2) :
      witnessPStar.toEuclideanLin (EuclideanSpace.single j 1) =
        b ⟨j.1, by rw [Fintype.card_fin]; omega⟩ := by
    have hbi : b ⟨j.1, by rw [Fintype.card_fin]; omega⟩ =
        witnessU.toEuclideanLin (EuclideanSpace.single ⟨j.1, by omega⟩ 1) := by
      simp [b, v, e3]
    rw [hbi]
    ext r
    change (witnessPStar *ᵥ (EuclideanSpace.single j (1 : ℂ)).ofLp) r =
      (witnessU *ᵥ (EuclideanSpace.single (⟨j.1, by omega⟩ : Fin 3) (1 : ℂ)).ofLp) r
    simp [witnessPStar, PiLp.ofLp_single, Matrix.mulVec_single]
  have hP_star : witnessPStar.IsUnitaryCols := by
    let J : Matrix (Fin 3) (Fin 2) ℂ :=
      Matrix.of fun (r : Fin 3) (j : Fin 2) ↦ if r.1 = j.1 then 1 else 0
    have hJ : J.IsUnitaryCols := by
      rw [isUnitaryCols_iff]
      ext j₁ j₂
      fin_cases j₁ <;> fin_cases j₂ <;> simp [J, Matrix.mul_apply, Fin.sum_univ_three]
    have hUJ : witnessU * J = witnessPStar := by
      ext r j
      fin_cases j <;> simp [witnessU, J, witnessPStar, Matrix.mul_apply, Fin.sum_univ_three]
    rw [← hUJ]
    exact witnessU_isUnitaryCols.mul hJ
  have htop : IsTopEigenspace hH 2 (LinearMap.range witnessPStar.toEuclideanLin) := by
    refine ⟨b, hb_eig, ?_⟩
    rw [← span_cols_eq_range_toEuclideanLin witnessPStar, b.spanIndices_eq_span]
    congr 1
    ext x
    simp only [Set.mem_range, Set.mem_image, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_univ, true_and, hP_star_col]
    exact ⟨fun ⟨j, hj⟩ ↦ ⟨⟨j.1, by rw [Fintype.card_fin]; omega⟩, j.2, hj⟩,
      fun ⟨i, hi, hx⟩ ↦ ⟨⟨i.1, hi⟩, hx⟩⟩
  have hgap : 0 < hH.eigenvalues₀ ⟨2 - 1, by rw [Fintype.card_fin]; omega⟩ -
      hH.eigenvalues₀ ⟨2, by rw [Fintype.card_fin]; omega⟩ := by
    rw [heig_eq]
    dsimp only [μ, Function.comp_apply, e3]
    norm_num [witnessDiag]
  exact ⟨hgap, hP_star, htop⟩

private lemma witnessP_mem_and_res_pos :
    witnessP.IsUnitaryCols ∧
      witnessP ≠ witnessPStar ∧
      0 < (witnessH * witnessP - witnessP * (witnessPᴴ * witnessH * witnessP)).matrixFrobNorm := by
  have hP : witnessP.IsUnitaryCols := by
    rw [isUnitaryCols_iff]
    ext j₁ j₂
    fin_cases j₁ <;> fin_cases j₂
    all_goals
      apply Complex.ext <;>
        simp [-Complex.ofReal_div, witnessP, Matrix.mul_apply, conjTranspose_apply,
          Fin.sum_univ_three]
    norm_num
  have hP_ne : witnessP ≠ witnessPStar := by
    intro hEq
    have h20 := congrFun (congrFun hEq 2) 0
    simp [witnessP, witnessPStar, witnessU] at h20
  have hres_ne : witnessH * witnessP - witnessP * (witnessPᴴ * witnessH * witnessP) ≠ 0 := by
    have hHP_eq : witnessH * witnessP =
        Matrix.of fun i j ↦ match i.1, j.1 with
          | 0, 0 => 102 / 5
          | 0, 1 => -12 * Complex.I
          | 1, 0 => 36 * Complex.I / 5
          | 1, 1 => 41
          | _, _ => 0 := by
      rw [witnessH_eq]
      ext i j
      fin_cases i <;> fin_cases j
      all_goals
        apply Complex.ext <;>
          simp [-Complex.ofReal_div, witnessP, Matrix.mul_apply, Fin.sum_univ_three]
      all_goals norm_num
    have hPHP01 : (witnessPᴴ * witnessH * witnessP) 0 1 = -36 * Complex.I / 5 := by
      rw [Matrix.mul_assoc, hHP_eq]
      apply Complex.ext <;>
        simp [-Complex.ofReal_div, witnessP, Matrix.mul_apply, conjTranspose_apply,
          Fin.sum_univ_three];
        norm_num
    have hPHP11 : (witnessPᴴ * witnessH * witnessP) 1 1 = 41 := by
      rw [Matrix.mul_assoc, hHP_eq]
      apply Complex.ext <;>
        simp [-Complex.ofReal_div, witnessP, Matrix.mul_apply, conjTranspose_apply,
          Fin.sum_univ_three]
    intro h0
    have h21 := congrFun (congrFun h0 2) 1
    have hval : (witnessH * witnessP - witnessP * (witnessPᴴ * witnessH * witnessP)) 2 1 =
        (144 / 25 : ℂ) * Complex.I := by
      rw [Matrix.sub_apply, hHP_eq, Matrix.mul_apply, Fin.sum_univ_two, hPHP01, hPHP11]
      apply Complex.ext <;> simp [witnessP]; norm_num
    rw [hval, Matrix.zero_apply] at h21
    have him := congrArg Complex.im h21
    norm_num at him
  have hres_pos :
      0 < (witnessH * witnessP - witnessP * (witnessPᴴ * witnessH * witnessP)).matrixFrobNorm :=
    lt_of_le_of_ne (matrixFrobNorm_nonneg _)
      (Ne.symm (matrixFrobNorm_eq_zero_iff.not.mpr hres_ne))
  exact ⟨hP, hP_ne, hres_pos⟩

/-- **Intended-domain complex `3 × 3`, `k = 2` non-vacuity witness.**
Constructs a non-diagonal Hermitian matrix `H : Matrix (Fin 3) (Fin 3) ℂ` with `(H 0 1).im ≠ 0`
(obtained by conjugating `diagonal (50, 25, 0)` by a rational complex `3 × 3` unitary matrix),
its top-`2` eigenspace Stiefel frame `P_star : Matrix (Fin 3) (Fin 2) ℂ` (`P_star.IsUnitaryCols`),
and a distinct Stiefel frame `P : Matrix (Fin 3) (Fin 2) ℂ` (`P.IsUnitaryCols`) satisfying all
hypotheses of `Papers.arxiv_2601_04479.ritzResidual_le_sinPrincipalAngleDiag_le_sqrt_trace_sub`
together with `P ≠ P_star` and strictly positive Rayleigh–Ritz residual norm
`0 < (H * P - P * (Pᴴ * H * P)).matrixFrobNorm`. -/
theorem extremal_eigenspace_complex_fin_three_witness :
    ∃ (H : Matrix (Fin 3) (Fin 3) ℂ) (hH : H.IsHermitian)
      (P_star P : Matrix (Fin 3) (Fin 2) ℂ),
      (H 0 1).im ≠ 0 ∧
      0 < (2 : ℕ) ∧ (2 : ℕ) < 3 ∧
      P_star.IsUnitaryCols ∧
      IsTopEigenspace hH 2 (LinearMap.range P_star.toEuclideanLin) ∧
      0 < hH.eigenvalues₀ ⟨2 - 1, by rw [Fintype.card_fin]; omega⟩ -
        hH.eigenvalues₀ ⟨2, by rw [Fintype.card_fin]; omega⟩ ∧
      P.IsUnitaryCols ∧
      P ≠ P_star ∧
      0 < (H * P - P * (Pᴴ * H * P)).matrixFrobNorm ∧
      (let η : ℝ := RCLike.re ((P_starᴴ * H * P_star).trace - (Pᴴ * H * P).trace)
       let ε : ℝ := Real.sqrt (η / (hH.eigenvalues₀ ⟨2 - 1, by rw [Fintype.card_fin]; omega⟩ -
         hH.eigenvalues₀ ⟨2, by rw [Fintype.card_fin]; omega⟩))
       0 < (H * P - P * (Pᴴ * H * P)).matrixFrobNorm /
           (hH.eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; omega⟩ -
             hH.eigenvalues₀ ⟨3 - 1, by rw [Fintype.card_fin]; omega⟩) ∧
       (H * P - P * (Pᴴ * H * P)).matrixFrobNorm /
           (hH.eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; omega⟩ -
             hH.eigenvalues₀ ⟨3 - 1, by rw [Fintype.card_fin]; omega⟩) ≤
         ((LinearMap.range P.toEuclideanLin).sinPrincipalAngleDiag 2
           (LinearMap.range P_star.toEuclideanLin)).matrixFrobNorm ∧
       ((LinearMap.range P.toEuclideanLin).sinPrincipalAngleDiag 2
         (LinearMap.range P_star.toEuclideanLin)).matrixFrobNorm ≤ ε) := by
  have hH01_im : (witnessH 0 1).im ≠ 0 := by
    rw [witnessH_eq]
    simp
  obtain ⟨hgap, hP_star, htop⟩ := witnessH_eigen_setup
  obtain ⟨hP, hP_ne, hres_pos⟩ := witnessP_mem_and_res_pos
  have hspread_pos :=
    spectralSpread_pos_of_eigenvalues₀_gap_pos (by omega) (by omega) witnessH_isHermitian hgap
  have hmain := ritzResidual_le_sinPrincipalAngleDiag_le_sqrt_trace_sub
    (by omega) (by omega) witnessH_isHermitian hP_star htop hgap hP
  exact ⟨witnessH, witnessH_isHermitian, witnessPStar, witnessP, hH01_im, by omega, by omega,
    hP_star, htop, hgap, hP, hP_ne, hres_pos, div_pos hres_pos hspread_pos, hmain.1, hmain.2⟩

end ComplexWitness

end

end

end Papers.arxiv_2601_04479
