module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georgi Ivanov, Narmeen Oozeer, Shivam
   Raval, Tasana Pejovic, Shriyash Upadhyay, Amir Abdullah, "Spectral Superposition: A Theory of
   Feature Geometry", arXiv:2602.02224 (v1), https://arxiv.org/abs/2602.02224. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2602_02224.Basic

import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Spectral Correspondence, Intertwining, and Feature Dimensionality

Formalizes the Gram--frame spectral correspondence, intertwining identities, orthogonal activation
space decomposition, per-feature fractional dimensionality $D_i$, Rayleigh quotient $\kappa_i$, and
spectral weights $p_{i,e}$ from `arXiv:2602.02224v1`.

## Main declarations

* `Papers.arxiv_2602_02224.ker_frameMatrix_eq_ker_transpose`,
  `Papers.arxiv_2602_02224.ker_gramMatrix_eq_ker`,
  `Papers.arxiv_2602_02224.range_frameMatrix_eq_range`: kernel and range identities for $W^\top W$
  and $W W^\top$.
* `Papers.arxiv_2602_02224.inducedFrameProj`,
  `Papers.arxiv_2602_02224.frameMatrix_eq_sum_inducedFrameProj`,
  `Papers.arxiv_2602_02224.range_inducedFrameProj_eq_map_range`,
  `Papers.arxiv_2602_02224.finrank_range_inducedFrameProj_eq`: lifted activation-space spectral
  projectors $P_\mu = \mu^{-1} W E_\mu W^\top$ and spectral correspondence.
* `Papers.arxiv_2602_02224.inducedFrameProj_mul_eq`,
  `Papers.arxiv_2602_02224.transpose_mul_inducedFrameProj_eq`,
  `Papers.arxiv_2602_02224.isCompl_iSup_range_inducedFrameProj_ker_transpose`,
  `Papers.arxiv_2602_02224.inducedFrameProj_eq_spectralProj_frameMatrix`,
  `Papers.arxiv_2602_02224.posEigenvalueFinset_frameMatrix_eq`: spectral intertwining and shared
  positive spectrum.
* `Papers.arxiv_2602_02224.featureDim`, `Papers.arxiv_2602_02224.rayleighQuotient`,
  `Papers.arxiv_2602_02224.spectralWeight`,
  `Papers.arxiv_2602_02224.featureDim_eq_gram_sq_div`,
  `Papers.arxiv_2602_02224.featureDim_eq_norm_sq_div_rayleighQuotient`: fractional
  dimensionality, Rayleigh quotient, spectral weights, and their Gram/frame formulas.

## Source correspondence

From `arXiv:2602.02224v1`:
* Appendix B (`\label{lemma:kernels}`, `paper_components/7_appendix.tex`, lines 194–259):
  `ker_frameMatrix_eq_ker_transpose`, `ker_gramMatrix_eq_ker`, `isSymm_inducedFrameProj`,
  `inducedFrameProj_mul_self`, `inducedFrameProj_mul_of_ne`, `frameMatrix_eq_sum_inducedFrameProj`,
  `range_inducedFrameProj_eq_map_range`, `finrank_range_inducedFrameProj_eq`,
  `inducedFrameProj_mul_eq`, `transpose_mul_inducedFrameProj_eq`,
  `frameMatrix_mul_inducedFrameProj`, `sum_inducedFrameProj_eq_mul_hermitianPseudoInverse`,
  `isCompl_iSup_range_inducedFrameProj_ker_transpose`.
* Section 3 (`paper_components/3_generalizable_tools.tex`, lines 13–26) and Appendix B.8
  (`\label{lemma:dimensionality_gram}`,
  `paper_components/7_appendix.tex`, lines 365–384): `featureDim`, `rayleighQuotient`,
  `spectralWeight`, `featureDim_eq_gram_sq_div`, `featureDim_eq_norm_sq_div_rayleighQuotient`.

## Formalization Notes

None.
-/

@[expose] public noncomputable section

namespace Papers.arxiv_2602_02224

open scoped InnerProductSpace Matrix MatrixOrder

private lemma toEuclideanLin_mul_apply {a b c : Type*} [Fintype b] [DecidableEq b] [Fintype c]
    [DecidableEq c] (A : Matrix a b ℝ) (B : Matrix b c ℝ) (x : EuclideanSpace ℝ c) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  simp [Matrix.toEuclideanLin]

private lemma sum_mul_matrix {ι a b c : Type*} [Fintype b] (s : Finset ι) (f : ι → Matrix a b ℝ)
    (B : Matrix b c ℝ) : (∑ i ∈ s, f i) * B = ∑ i ∈ s, f i * B := by
  ext x y
  simp only [Matrix.mul_apply, Matrix.sum_apply, Finset.sum_mul]
  exact Finset.sum_comm

/-! ### Kernels, Spectral Correspondence, and Spectral Intertwining (Lemmas B.2–B.4) -/

section KernelsAndRanks

variable {m n : Type*} [Fintype m] [Fintype n]

private lemma inner_toEuclideanLin_transpose [DecidableEq m] [DecidableEq n] (W : Matrix m n ℝ)
    (x : EuclideanSpace ℝ n) (y : EuclideanSpace ℝ m) :
    ⟪W.toEuclideanLin x, y⟫_ℝ = ⟪x, Wᵀ.toEuclideanLin y⟫_ℝ := by
  rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    Matrix.conjTranspose_eq_transpose_of_trivial]

/-- Lemma B.2(i): $\ker(W W^\top) = \ker(W^\top)$ in activation space $\mathbb{R}^m$. -/
theorem ker_frameMatrix_eq_ker_transpose [DecidableEq m] (W : Matrix m n ℝ) :
    LinearMap.ker (frameMatrix W).toEuclideanLin = LinearMap.ker Wᵀ.toEuclideanLin := by
  classical
  ext y
  simp only [LinearMap.mem_ker]
  constructor
  · intro hy
    have h0 : ⟪y, (frameMatrix W).toEuclideanLin y⟫_ℝ = 0 := by rw [hy, inner_zero_right]
    rw [frameMatrix_def, toEuclideanLin_mul_apply, real_inner_comm, inner_toEuclideanLin_transpose,
      real_inner_self_eq_norm_sq] at h0
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
  · intro hy
    rw [frameMatrix_def, toEuclideanLin_mul_apply, hy, map_zero]

/-- Lemma B.2(ii): $\ker(W^\top W) = \ker(W)$ in feature-index space $\mathbb{R}^n$. -/
theorem ker_gramMatrix_eq_ker [DecidableEq n] (W : Matrix m n ℝ) :
    LinearMap.ker (gramMatrix W).toEuclideanLin = LinearMap.ker W.toEuclideanLin := by
  simpa [gramMatrix_def, frameMatrix_def] using ker_frameMatrix_eq_ker_transpose Wᵀ

/-- Orthogonal complement identity $(\mathrm{Im}(W))^\perp = \ker(W^\top)$. -/
theorem range_orthogonal_eq_ker_transpose [DecidableEq m] [DecidableEq n] (W : Matrix m n ℝ) :
    (LinearMap.range W.toEuclideanLin)ᗮ = LinearMap.ker Wᵀ.toEuclideanLin := by
  ext y
  rw [Submodule.mem_orthogonal, LinearMap.mem_ker]
  constructor
  · intro hy
    exact inner_self_eq_zero.mp (by
      rw [← inner_toEuclideanLin_transpose]; exact hy _ ⟨Wᵀ.toEuclideanLin y, rfl⟩)
  · rintro hy _ ⟨x, rfl⟩
    rw [inner_toEuclideanLin_transpose, hy, inner_zero_right]

/-- Equality of ranges $\mathrm{Im}(W W^\top) = \mathrm{Im}(W)$ in $\mathbb{R}^m$. -/
theorem range_frameMatrix_eq_range [DecidableEq m] [DecidableEq n] (W : Matrix m n ℝ) :
    LinearMap.range (frameMatrix W).toEuclideanLin = LinearMap.range W.toEuclideanLin := by
  have horth : (LinearMap.range (frameMatrix W).toEuclideanLin)ᗮ =
      (LinearMap.range W.toEuclideanLin)ᗮ := by
    rw [range_orthogonal_eq_ker_transpose, range_orthogonal_eq_ker_transpose,
      isSymm_frameMatrix W, ker_frameMatrix_eq_ker_transpose]
  have h1 := Submodule.orthogonal_orthogonal (LinearMap.range (frameMatrix W).toEuclideanLin)
  have h2 := Submodule.orthogonal_orthogonal (LinearMap.range W.toEuclideanLin)
  rw [← h1, ← h2, horth]

/-- Rank equality $\mathrm{rank}(W W^\top) = \mathrm{rank}(W)$. -/
theorem rank_frameMatrix_eq_rank (W : Matrix m n ℝ) : (frameMatrix W).rank = W.rank := by
  classical exact Matrix.rank_self_mul_transpose W

/-- Rank equality $\mathrm{rank}(W^\top W) = \mathrm{rank}(W)$. -/
theorem rank_gramMatrix_eq_rank (W : Matrix m n ℝ) : (gramMatrix W).rank = W.rank := by
  classical exact Matrix.rank_transpose_mul_self W

end KernelsAndRanks

section InducedFrameProjAlgebraic

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- Annihilation $W E_0 = 0$ of the zero-eigenvalue Gram projector by $W$. -/
theorem mul_spectralProj_gramMatrix_zero (W : Matrix m n ℝ) :
    W * spectralProj (gramMatrix W) 0 = 0 := by
  classical
  apply Matrix.toEuclideanLin.injective
  refine LinearMap.ext fun x ↦ ?_
  have hx : (spectralProj (gramMatrix W) 0).toEuclideanLin x ∈
      LinearMap.ker (gramMatrix W).toEuclideanLin := by
    rw [LinearMap.mem_ker]
    simpa using (mem_range_spectralProj_iff (isHermitian_gramMatrix W) 0
      ((spectralProj (gramMatrix W) 0).toEuclideanLin x)).mp ⟨x, rfl⟩
  rw [ker_gramMatrix_eq_ker, LinearMap.mem_ker] at hx
  rw [toEuclideanLin_mul_apply, hx, map_zero, LinearMap.zero_apply]

/-- The induced activation-space spectral projector
$P_\mu := \mu^{-1} W E_\mu W^\top \in \mathbb{R}^{m \times m}$ lifted from the Gram projector
$E_\mu = \mathrm{spectralProj}(W^\top W, \mu)$. -/
def inducedFrameProj (W : Matrix m n ℝ) (μ : ℝ) : Matrix m m ℝ :=
  μ⁻¹ • (W * spectralProj (gramMatrix W) μ * Wᵀ)

lemma inducedFrameProj_def (W : Matrix m n ℝ) (μ : ℝ) :
    inducedFrameProj W μ = μ⁻¹ • (W * spectralProj (gramMatrix W) μ * Wᵀ) := rfl

/-- Lemma B.3(i), symmetry part: $P_\mu$ is symmetric ($P_\mu^\top = P_\mu$). -/
theorem isSymm_inducedFrameProj (W : Matrix m n ℝ) (μ : ℝ) :
    (inducedFrameProj W μ).IsSymm := by
  change (inducedFrameProj W μ)ᵀ = inducedFrameProj W μ
  simp only [inducedFrameProj, Matrix.transpose_smul, Matrix.transpose_mul,
    Matrix.transpose_transpose, transpose_spectralProj, Matrix.mul_assoc]

theorem isHermitian_inducedFrameProj (W : Matrix m n ℝ) (μ : ℝ) :
    (inducedFrameProj W μ).IsHermitian :=
  isSymm_inducedFrameProj W μ

@[simp]
lemma transpose_inducedFrameProj (W : Matrix m n ℝ) (μ : ℝ) :
    (inducedFrameProj W μ)ᵀ = inducedFrameProj W μ :=
  isSymm_inducedFrameProj W μ

/-- Lemma B.4(i), left intertwining: $P_\mu W = W E_\mu$ for $\mu \neq 0$. -/
theorem inducedFrameProj_mul_eq (W : Matrix m n ℝ) {μ : ℝ} (hμ : μ ≠ 0) :
    inducedFrameProj W μ * W = W * spectralProj (gramMatrix W) μ := by
  calc μ⁻¹ • (W * spectralProj (gramMatrix W) μ * Wᵀ) * W
      = μ⁻¹ • (W * (spectralProj (gramMatrix W) μ * gramMatrix W)) := by
          simp only [gramMatrix_def, Matrix.smul_mul, Matrix.mul_assoc]
    _ = W * spectralProj (gramMatrix W) μ := by
          rw [spectralProj_mul (isHermitian_gramMatrix W) μ, Matrix.mul_smul, smul_smul,
            inv_mul_cancel₀ hμ, one_smul]

/-- Lemma B.4(i), right intertwining: $W^\top P_\mu = E_\mu W^\top$ for $\mu \neq 0$. -/
theorem transpose_mul_inducedFrameProj_eq (W : Matrix m n ℝ) {μ : ℝ} (hμ : μ ≠ 0) :
    Wᵀ * inducedFrameProj W μ = spectralProj (gramMatrix W) μ * Wᵀ := by
  have h := congrArg Matrix.transpose (inducedFrameProj_mul_eq W hμ)
  simpa [Matrix.transpose_mul] using h

/-- Lemma B.3(i), idempotence part: for $\mu \neq 0$, $P_\mu^2 = P_\mu$. -/
theorem inducedFrameProj_mul_self (W : Matrix m n ℝ) {μ : ℝ} (hμ : μ ≠ 0) :
    inducedFrameProj W μ * inducedFrameProj W μ = inducedFrameProj W μ := by
  calc inducedFrameProj W μ * (μ⁻¹ • (W * spectralProj (gramMatrix W) μ * Wᵀ))
      = μ⁻¹ • ((inducedFrameProj W μ * W) * spectralProj (gramMatrix W) μ * Wᵀ) := by
          simp only [Matrix.mul_smul, Matrix.mul_assoc]
    _ = inducedFrameProj W μ := by
          rw [inducedFrameProj_mul_eq W hμ, Matrix.mul_assoc W, spectralProj_mul_self]
          rfl

/-- Lemma B.3(ii): for $\mu \neq \nu$, $P_\mu P_\nu = 0$. -/
theorem inducedFrameProj_mul_of_ne (W : Matrix m n ℝ) {μ ν : ℝ} (h : μ ≠ ν) :
    inducedFrameProj W μ * inducedFrameProj W ν = 0 := by
  by_cases hμ : μ = 0
  · subst hμ; simp [inducedFrameProj]
  · calc inducedFrameProj W μ * (ν⁻¹ • (W * spectralProj (gramMatrix W) ν * Wᵀ))
        = ν⁻¹ • ((inducedFrameProj W μ * W) * spectralProj (gramMatrix W) ν * Wᵀ) := by
            simp only [Matrix.mul_smul, Matrix.mul_assoc]
      _ = ν⁻¹ • (W * (spectralProj (gramMatrix W) μ * spectralProj (gramMatrix W) ν) * Wᵀ) := by
            rw [inducedFrameProj_mul_eq W hμ, Matrix.mul_assoc W]
      _ = 0 := by simp [spectralProj_mul_of_ne (gramMatrix W) h]

/-- Lemma B.3(iii): spectral decomposition $F = W W^\top = \sum_{\mu \in \mathcal{E}_+} \mu P_\mu$
of the frame operator. -/
theorem frameMatrix_eq_sum_inducedFrameProj (W : Matrix m n ℝ) :
    frameMatrix W = ∑ μ ∈ posEigenvalueFinset (gramMatrix W), μ • inducedFrameProj W μ := by
  have hterm : ∀ μ ∈ posEigenvalueFinset (gramMatrix W),
      μ • inducedFrameProj W μ = W * spectralProj (gramMatrix W) μ * Wᵀ := fun μ hμ ↦ by
    have hne : μ ≠ 0 := (mem_posEigenvalueFinset_iff.mp hμ).2.ne'
    rw [inducedFrameProj, smul_smul, mul_inv_cancel₀ hne, one_smul]
  rw [Finset.sum_congr rfl hterm, ← sum_mul_matrix, ← Matrix.mul_sum,
    ← one_sub_spectralProj_zero_eq_sum_posEigenvalueFinset (posSemidef_gramMatrix W),
    Matrix.mul_sub, Matrix.mul_one, mul_spectralProj_gramMatrix_zero, sub_zero, frameMatrix_def]

/-- Lemma B.4(ii), left eigenvalue identity: $F P_\mu = \mu P_\mu$ for $\mu \neq 0$. -/
theorem frameMatrix_mul_inducedFrameProj (W : Matrix m n ℝ) {μ : ℝ} (hμ : μ ≠ 0) :
    frameMatrix W * inducedFrameProj W μ = μ • inducedFrameProj W μ := by
  calc (W * Wᵀ) * inducedFrameProj W μ
      = W * (Wᵀ * inducedFrameProj W μ) := by rw [Matrix.mul_assoc]
    _ = W * (spectralProj (gramMatrix W) μ * Wᵀ) := by rw [transpose_mul_inducedFrameProj_eq W hμ]
    _ = μ • inducedFrameProj W μ := by
        rw [inducedFrameProj, smul_smul, mul_inv_cancel₀ hμ, one_smul, Matrix.mul_assoc]

/-- Lemma B.4(ii), right eigenvalue identity: $P_\mu F = \mu P_\mu$ for $\mu \neq 0$. -/
theorem inducedFrameProj_mul_frameMatrix (W : Matrix m n ℝ) {μ : ℝ} (hμ : μ ≠ 0) :
    inducedFrameProj W μ * frameMatrix W = μ • inducedFrameProj W μ := by
  calc inducedFrameProj W μ * (W * Wᵀ)
      = (inducedFrameProj W μ * W) * Wᵀ := by rw [Matrix.mul_assoc]
    _ = W * spectralProj (gramMatrix W) μ * Wᵀ := by rw [inducedFrameProj_mul_eq W hμ]
    _ = μ • inducedFrameProj W μ := by
        rw [inducedFrameProj, smul_smul, mul_inv_cancel₀ hμ, one_smul]

/-- Sum of induced projectors equals $W M^+ W^\top$. -/
theorem sum_inducedFrameProj_eq_mul_hermitianPseudoInverse (W : Matrix m n ℝ) :
    ∑ μ ∈ posEigenvalueFinset (gramMatrix W), inducedFrameProj W μ =
      W * (gramMatrix W).hermitianPseudoInverse * Wᵀ := by
  rw [hermitianPseudoInverse_eq_sum_posEigenvalueFinset (posSemidef_gramMatrix W),
    Matrix.mul_sum, sum_mul_matrix]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  simp [inducedFrameProj, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]

end InducedFrameProjAlgebraic

section InducedFrameProjEuclidean

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- Lemma B.3(iv): range identity $\mathrm{Im}(P_\mu) = W(\mathrm{Im}(E_\mu))$ for $\mu \neq 0$. -/
theorem range_inducedFrameProj_eq_map_range (W : Matrix m n ℝ) {μ : ℝ} (hμ : μ ≠ 0) :
    LinearMap.range (inducedFrameProj W μ).toEuclideanLin =
      Submodule.map W.toEuclideanLin
        (LinearMap.range (spectralProj (gramMatrix W) μ).toEuclideanLin) := by
  ext y
  constructor
  · rintro ⟨z, rfl⟩
    refine ⟨μ⁻¹ • (spectralProj (gramMatrix W) μ * Wᵀ).toEuclideanLin z, ?_, ?_⟩
    · exact ⟨μ⁻¹ • Wᵀ.toEuclideanLin z, by rw [map_smul, toEuclideanLin_mul_apply]⟩
    · simp [inducedFrameProj, Matrix.mul_assoc, Matrix.toEuclideanLin]
  · rintro ⟨u, hu, rfl⟩
    have hEu : (spectralProj (gramMatrix W) μ).toEuclideanLin u = u := by
      rcases hu with ⟨v, rfl⟩
      rw [← toEuclideanLin_mul_apply, spectralProj_mul_self]
    refine ⟨W.toEuclideanLin u, ?_⟩
    calc (inducedFrameProj W μ).toEuclideanLin (W.toEuclideanLin u)
        = (inducedFrameProj W μ * W).toEuclideanLin u := (toEuclideanLin_mul_apply _ _ _).symm
      _ = (W * spectralProj (gramMatrix W) μ).toEuclideanLin u := by
          rw [inducedFrameProj_mul_eq W hμ]
      _ = W.toEuclideanLin u := by rw [toEuclideanLin_mul_apply, hEu]

/-- Corollary to Lemma B.3(iv): $\dim \mathrm{Im}(P_\mu) = \dim \mathrm{Im}(E_\mu)$ for
$\mu \neq 0$. -/
theorem finrank_range_inducedFrameProj_eq (W : Matrix m n ℝ) {μ : ℝ} (hμ : μ ≠ 0) :
    Module.finrank ℝ (LinearMap.range (inducedFrameProj W μ).toEuclideanLin) =
      Module.finrank ℝ (LinearMap.range (spectralProj (gramMatrix W) μ).toEuclideanLin) := by
  rw [range_inducedFrameProj_eq_map_range W hμ]
  set U := LinearMap.range (spectralProj (gramMatrix W) μ).toEuclideanLin
  let f : U →ₗ[ℝ] EuclideanSpace ℝ m := W.toEuclideanLin.comp U.subtype
  have hmap : Submodule.map W.toEuclideanLin U = LinearMap.range f := by
    ext y
    simp only [Submodule.mem_map, LinearMap.mem_range, f, LinearMap.comp_apply,
      Submodule.coe_subtype]
    exact ⟨fun ⟨u, hu, h⟩ ↦ ⟨⟨u, hu⟩, h⟩, fun ⟨⟨u, hu⟩, h⟩ ↦ ⟨u, hu, h⟩⟩
  have hinj : Function.Injective f := by
    intro u₁ u₂ heq
    have hsub : u₁ - u₂ ∈ LinearMap.ker f := by
      rw [LinearMap.mem_ker, map_sub, sub_eq_zero]; exact heq
    have hval : (u₁ - u₂ : U).1 ∈ LinearMap.ker (gramMatrix W).toEuclideanLin := by
      rw [ker_gramMatrix_eq_ker]; exact hsub
    have hM : (gramMatrix W).toEuclideanLin (u₁ - u₂ : U).1 = μ • (u₁ - u₂ : U).1 :=
      (mem_range_spectralProj_iff (isHermitian_gramMatrix W) μ _).mp (u₁ - u₂).2
    rw [LinearMap.mem_ker] at hval
    rw [hval] at hM
    exact sub_eq_zero.mp (Subtype.ext ((smul_eq_zero.mp hM.symm).resolve_left hμ))
  rw [hmap]
  exact (LinearEquiv.ofInjective f hinj).finrank_eq.symm

/-- Sum of induced projectors equals the orthogonal range projector $(W W^\top)(W W^\top)^+$
onto $\mathrm{Im}(W) = \ker(W^\top)^\perp$. -/
theorem sum_inducedFrameProj_eq_hermitianRangeProj (W : Matrix m n ℝ) :
    ∑ μ ∈ posEigenvalueFinset (gramMatrix W), inducedFrameProj W μ =
      (frameMatrix W).hermitianRangeProj := by
  set S := ∑ μ ∈ posEigenvalueFinset (gramMatrix W), inducedFrameProj W μ
  have hS_sym : S.IsHermitian := by change Sᵀ = S; simp [S, Matrix.transpose_sum]
  have hS_idem : S * S = S := by
    dsimp only [S]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun μ hμ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_eq_single μ]
    · exact inducedFrameProj_mul_self W (mem_posEigenvalueFinset_iff.mp hμ).2.ne'
    · intro ν _ hνμ; exact inducedFrameProj_mul_of_ne W (Ne.symm hνμ)
    · intro h; exact absurd hμ h
  apply Matrix.toEuclideanLin.injective
  rw [Matrix.toEuclideanLin_hermitianRangeProj (isHermitian_frameMatrix W)]
  have hp : S.toEuclideanLin.IsSymmetricProjection := by
    refine ⟨LinearMap.ext fun x ↦ ?_, Matrix.isSymmetric_toEuclideanLin_iff.mpr hS_sym⟩
    change S.toEuclideanLin (S.toEuclideanLin x) = S.toEuclideanLin x
    rw [← toEuclideanLin_mul_apply, hS_idem]
  have hr : LinearMap.range S.toEuclideanLin = LinearMap.range W.toEuclideanLin := by
    apply le_antisymm
    · rintro _ ⟨y, rfl⟩
      dsimp only [S]
      rw [sum_inducedFrameProj_eq_mul_hermitianPseudoInverse]
      exact ⟨((gramMatrix W).hermitianPseudoInverse * Wᵀ).toEuclideanLin y, by
        rw [Matrix.mul_assoc]; exact (toEuclideanLin_mul_apply W _ y).symm⟩
    · rintro _ ⟨x, rfl⟩
      have hSW : S * W = W := by
        dsimp only [S]
        rw [sum_mul_matrix]
        have hcongr : ∑ μ ∈ posEigenvalueFinset (gramMatrix W), inducedFrameProj W μ * W =
            W * ∑ μ ∈ posEigenvalueFinset (gramMatrix W), spectralProj (gramMatrix W) μ := by
          rw [Matrix.mul_sum]
          exact Finset.sum_congr rfl fun μ hμ ↦
            inducedFrameProj_mul_eq W (mem_posEigenvalueFinset_iff.mp hμ).2.ne'
        rw [hcongr,
          ← one_sub_spectralProj_zero_eq_sum_posEigenvalueFinset (posSemidef_gramMatrix W),
          Matrix.mul_sub, Matrix.mul_one, mul_spectralProj_gramMatrix_zero, sub_zero]
      exact ⟨W.toEuclideanLin x, by rw [← toEuclideanLin_mul_apply, hSW]⟩
  have hr' : LinearMap.range S.toEuclideanLin =
      LinearMap.range (frameMatrix W).toEuclideanLin := by
    rw [hr, range_frameMatrix_eq_range]
  exact hp.ext (Submodule.isSymmetricProjection_starProjection _) (by simpa using hr')

/-- Pairwise orthogonality $\mathrm{Im}(P_\mu) \perp \mathrm{Im}(P_\nu)$ for distinct positive
eigenvalues $\mu \neq \nu$. -/
theorem orthogonal_range_inducedFrameProj (W : Matrix m n ℝ) {μ ν : ℝ} (h : μ ≠ ν) :
    Submodule.IsOrtho (LinearMap.range (inducedFrameProj W μ).toEuclideanLin)
      (LinearMap.range (inducedFrameProj W ν).toEuclideanLin) := by
  rw [Submodule.isOrtho_iff_inner_eq]
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
  have hsym : (inducedFrameProj W ν).toEuclideanLin.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr (isHermitian_inducedFrameProj W ν)
  rw [← hsym, ← toEuclideanLin_mul_apply, inducedFrameProj_mul_of_ne W h.symm, map_zero,
    LinearMap.zero_apply, inner_zero_left]

/-- Lemma B.4(iii): orthogonal direct-sum decomposition
$\mathbb{R}^m = \big(\bigoplus_{\mu \in \mathcal{E}_+} \mathrm{Im}(P_\mu)\big) \oplus
\ker(W^\top)$. -/
theorem isCompl_iSup_range_inducedFrameProj_ker_transpose (W : Matrix m n ℝ) :
    IsCompl
      (⨆ μ ∈ posEigenvalueFinset (gramMatrix W),
        LinearMap.range (inducedFrameProj W μ).toEuclideanLin)
      (LinearMap.ker Wᵀ.toEuclideanLin) := by
  have hsup : (⨆ μ ∈ posEigenvalueFinset (gramMatrix W),
      LinearMap.range (inducedFrameProj W μ).toEuclideanLin) =
      LinearMap.range W.toEuclideanLin := by
    apply le_antisymm
    · refine iSup₂_le fun μ hμ ↦ ?_
      rw [range_inducedFrameProj_eq_map_range W (mem_posEigenvalueFinset_iff.mp hμ).2.ne']
      exact LinearMap.map_le_range
    · rintro _ ⟨x, rfl⟩
      have h1 : W.toEuclideanLin x = (frameMatrix W).hermitianRangeProj.toEuclideanLin
          (W.toEuclideanLin x) :=
        ((Matrix.toEuclideanLin_hermitianRangeProj_apply_eq_self_iff (isHermitian_frameMatrix W) _
          ).mpr (by rw [range_frameMatrix_eq_range]; exact ⟨x, rfl⟩)).symm
      rw [h1, ← sum_inducedFrameProj_eq_hermitianRangeProj, map_sum, LinearMap.sum_apply]
      refine Submodule.sum_mem _ fun μ hμ ↦ ?_
      exact le_iSup₂ (f := fun ν _ ↦ LinearMap.range (inducedFrameProj W ν).toEuclideanLin)
        μ hμ ⟨W.toEuclideanLin x, rfl⟩
  rw [hsup, ← range_orthogonal_eq_ker_transpose]
  exact Submodule.isCompl_orthogonal _

/-- For every $\mu > 0$, the lifted projector $P_\mu = \mu^{-1} W E_\mu W^\top$ coincides with the
intrinsic spectral projector $\mathrm{spectralProj}(W W^\top, \mu)$ of the frame operator. -/
theorem inducedFrameProj_eq_spectralProj_frameMatrix (W : Matrix m n ℝ) {μ : ℝ} (hμ : 0 < μ) :
    inducedFrameProj W μ = spectralProj (frameMatrix W) μ := by
  have hne : μ ≠ 0 := hμ.ne'
  apply Matrix.toEuclideanLin.injective
  have hp₁ : (inducedFrameProj W μ).toEuclideanLin.IsSymmetricProjection := by
    refine ⟨LinearMap.ext fun x ↦ ?_,
      Matrix.isSymmetric_toEuclideanLin_iff.mpr (isHermitian_inducedFrameProj W μ)⟩
    change (inducedFrameProj W μ).toEuclideanLin ((inducedFrameProj W μ).toEuclideanLin x) = _
    rw [← toEuclideanLin_mul_apply, inducedFrameProj_mul_self W hne]
  have hp₂ : (spectralProj (frameMatrix W) μ).toEuclideanLin.IsSymmetricProjection := by
    refine ⟨LinearMap.ext fun x ↦ ?_,
      Matrix.isSymmetric_toEuclideanLin_iff.mpr (isHermitian_spectralProj (frameMatrix W) μ)⟩
    change (spectralProj (frameMatrix W) μ).toEuclideanLin
      ((spectralProj (frameMatrix W) μ).toEuclideanLin x) = _
    rw [← toEuclideanLin_mul_apply, spectralProj_mul_self]
  refine hp₁.ext hp₂ ?_
  ext y
  rw [mem_range_spectralProj_iff (isHermitian_frameMatrix W) μ y]
  constructor
  · rintro ⟨z, rfl⟩
    rw [← toEuclideanLin_mul_apply, frameMatrix_mul_inducedFrameProj W hne, map_smul,
      LinearMap.smul_apply]
  · intro hy
    have hy_range : y ∈ LinearMap.range (frameMatrix W).toEuclideanLin :=
      ⟨μ⁻¹ • y, by rw [map_smul, hy, smul_smul, inv_mul_cancel₀ hne, one_smul]⟩
    have hy_sum : y = ∑ ν ∈ posEigenvalueFinset (gramMatrix W),
        (inducedFrameProj W ν).toEuclideanLin y := by
      have h1 := ((Matrix.toEuclideanLin_hermitianRangeProj_apply_eq_self_iff
        (isHermitian_frameMatrix W) y).mpr hy_range).symm
      rw [← sum_inducedFrameProj_eq_hermitianRangeProj, map_sum, LinearMap.sum_apply] at h1
      exact h1
    have kill : ∀ ν ∈ posEigenvalueFinset (gramMatrix W), ν ≠ μ →
        (inducedFrameProj W ν).toEuclideanLin y = 0 := fun ν hν hνμ ↦ by
      have hν0 : ν ≠ 0 := (mem_posEigenvalueFinset_iff.mp hν).2.ne'
      have h1 : (inducedFrameProj W ν * frameMatrix W).toEuclideanLin y =
          μ • (inducedFrameProj W ν).toEuclideanLin y := by
        rw [toEuclideanLin_mul_apply, hy, map_smul]
      have h2 : (inducedFrameProj W ν * frameMatrix W).toEuclideanLin y =
          ν • (inducedFrameProj W ν).toEuclideanLin y := by
        rw [inducedFrameProj_mul_frameMatrix W hν0, map_smul, LinearMap.smul_apply]
      have hsub : (ν - μ) • (inducedFrameProj W ν).toEuclideanLin y = 0 := by
        rw [sub_smul, ← h2, h1, sub_self]
      exact (smul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hνμ)
    by_cases hmem : μ ∈ posEigenvalueFinset (gramMatrix W)
    · refine ⟨y, ?_⟩
      conv_rhs => rw [hy_sum]
      rw [Finset.sum_eq_single μ]
      · exact fun ν hν hνμ ↦ kill ν hν hνμ
      · intro h; exact absurd hmem h
    · have hy0 : y = 0 := by
        rw [hy_sum]
        exact Finset.sum_eq_zero fun ν hν ↦ kill ν hν (fun h ↦ hmem (h ▸ hν))
      simp [hy0]

/-- Equality of positive eigenvalue sets $\mathcal{E}_+(W W^\top) = \mathcal{E}_+(W^\top W)$. -/
theorem posEigenvalueFinset_frameMatrix_eq (W : Matrix m n ℝ) :
    posEigenvalueFinset (frameMatrix W) = posEigenvalueFinset (gramMatrix W) := by
  ext μ
  simp only [mem_posEigenvalueFinset_iff, ← mem_eigenvalueFinset_iff]
  refine and_congr_left fun hμ ↦ ?_
  rw [← spectralProj_ne_zero_iff (isHermitian_frameMatrix W),
    ← inducedFrameProj_eq_spectralProj_frameMatrix W hμ,
    ← spectralProj_ne_zero_iff (isHermitian_gramMatrix W)]
  constructor
  · intro hne hE
    exact hne (by simp [inducedFrameProj, hE])
  · intro hE hP
    have hdim := finrank_range_inducedFrameProj_eq W hμ.ne'
    rw [hP, map_zero, LinearMap.range_zero, finrank_bot] at hdim
    have hbot : LinearMap.range (spectralProj (gramMatrix W) μ).toEuclideanLin = ⊥ :=
      Submodule.finrank_eq_zero.mp hdim.symm
    refine hE (Matrix.toEuclideanLin.injective (LinearMap.ext fun x ↦ ?_))
    have hmem : (spectralProj (gramMatrix W) μ).toEuclideanLin x ∈
        LinearMap.range (spectralProj (gramMatrix W) μ).toEuclideanLin := ⟨x, rfl⟩
    rw [hbot, Submodule.mem_bot] at hmem
    simpa using hmem

end InducedFrameProjEuclidean

/-! ### Per-Feature Dimensionality, Rayleigh Quotient, and Spectral Weights -/

section FeatureDimGram

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Per-feature fractional dimensionality
$D_i = \|W_i\|^4 / \sum_{j} \langle W_i, W_j \rangle^2$. -/
def featureDim (W : Matrix m n ℝ) (i : n) : ℝ :=
  ‖Matrix.frameCol W i‖ ^ 4 / ∑ j : n, ⟪Matrix.frameCol W i, Matrix.frameCol W j⟫_ℝ ^ 2

lemma featureDim_def (W : Matrix m n ℝ) (i : n) :
    featureDim W i =
      ‖Matrix.frameCol W i‖ ^ 4 / ∑ j : n, ⟪Matrix.frameCol W i, Matrix.frameCol W j⟫_ℝ ^ 2 := rfl

/-- Diagonal entry of $M^2$ equals $\sum_j \langle W_i, W_j \rangle^2$. -/
theorem gramMatrix_sq_diag [DecidableEq n] (W : Matrix m n ℝ) (i : n) :
    (gramMatrix W ^ 2) i i = ∑ j : n, ⟪Matrix.frameCol W i, Matrix.frameCol W j⟫_ℝ ^ 2 := by
  rw [sq, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [gramMatrix_apply, gramMatrix_apply, real_inner_comm (Matrix.frameCol W j), sq]

/-- Lemma `lemma:dimensionality_gram`: $D_i = M_{ii}^2 / (M^2)_{ii}$. -/
theorem featureDim_eq_gram_sq_div [DecidableEq n] (W : Matrix m n ℝ) (i : n) :
    featureDim W i = (gramMatrix W i i) ^ 2 / (gramMatrix W ^ 2) i i := by
  rw [featureDim, gramMatrix_diag_eq_norm_sq, gramMatrix_sq_diag]
  ring

/-- Positivity $(M^2)_{ii} > 0$ for any nonzero column $W_i \neq 0$. -/
theorem gramMatrix_sq_diag_pos [DecidableEq n] {W : Matrix m n ℝ} {i : n}
    (hW : Matrix.frameCol W i ≠ 0) :
    0 < (gramMatrix W ^ 2) i i := by
  rw [gramMatrix_sq_diag]
  have hi : 0 < ⟪Matrix.frameCol W i, Matrix.frameCol W i⟫_ℝ ^ 2 := by
    rw [real_inner_self_eq_norm_sq]
    exact pow_pos (pow_pos (norm_pos_iff.mpr hW) 2) 2
  exact lt_of_lt_of_le hi
    (Finset.single_le_sum (f := fun j ↦ ⟪Matrix.frameCol W i, Matrix.frameCol W j⟫_ℝ ^ 2)
      (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i))

/-- Every nonzero feature satisfies $0 < D_i \le 1$. -/
theorem featureDim_pos {W : Matrix m n ℝ} {i : n} (hW : Matrix.frameCol W i ≠ 0) :
    0 < featureDim W i := by
  classical
  rw [featureDim_eq_gram_sq_div, gramMatrix_diag_eq_norm_sq]
  exact div_pos (pow_pos (pow_pos (norm_pos_iff.mpr hW) 2) 2) (gramMatrix_sq_diag_pos hW)

theorem featureDim_le_one (W : Matrix m n ℝ) (i : n) :
    featureDim W i ≤ 1 := by
  classical
  by_cases hW : Matrix.frameCol W i = 0
  · simp [featureDim, hW]
  · rw [featureDim_eq_gram_sq_div, div_le_one (gramMatrix_sq_diag_pos hW),
      gramMatrix_diag_eq_norm_sq, gramMatrix_sq_diag]
    have h1 : (‖Matrix.frameCol W i‖ ^ 2) ^ 2 =
        ⟪Matrix.frameCol W i, Matrix.frameCol W i⟫_ℝ ^ 2 := by
      rw [real_inner_self_eq_norm_sq]
    rw [h1]
    exact Finset.single_le_sum (f := fun j ↦ ⟪Matrix.frameCol W i, Matrix.frameCol W j⟫_ℝ ^ 2)
      (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)

end FeatureDimGram

section RayleighAndWeights

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]

/-- Rayleigh quotient $\kappa_i = (W_i^\top F W_i) / \|W_i\|^2$ of the frame operator at $W_i$. -/
def rayleighQuotient (W : Matrix m n ℝ) (i : n) : ℝ :=
  ⟪Matrix.frameCol W i, (frameMatrix W).toEuclideanLin (Matrix.frameCol W i)⟫_ℝ /
    ‖Matrix.frameCol W i‖ ^ 2

lemma rayleighQuotient_def (W : Matrix m n ℝ) (i : n) :
    rayleighQuotient W i =
      ⟪Matrix.frameCol W i, (frameMatrix W).toEuclideanLin (Matrix.frameCol W i)⟫_ℝ /
        ‖Matrix.frameCol W i‖ ^ 2 := rfl

/-- Diagonal entry of $M^2$ equals the quadratic form $W_i^\top F W_i$. -/
theorem gramMatrix_sq_diag_eq_inner_frameMatrix [DecidableEq n] (W : Matrix m n ℝ) (i : n) :
    (gramMatrix W ^ 2) i i =
      ⟪Matrix.frameCol W i, (frameMatrix W).toEuclideanLin (Matrix.frameCol W i)⟫_ℝ := by
  rw [gramMatrix_sq_diag, toEuclideanLin_frameMatrix, TauCeti.frameOperator_apply, inner_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [inner_smul_right, real_inner_comm (Matrix.frameCol W j), sq]

/-- Positivity $\kappa_i > 0$ of the Rayleigh quotient for any nonzero column $W_i \neq 0$. -/
theorem rayleighQuotient_pos {W : Matrix m n ℝ} {i : n} (hW : Matrix.frameCol W i ≠ 0) :
    0 < rayleighQuotient W i := by
  classical
  rw [rayleighQuotient, ← gramMatrix_sq_diag_eq_inner_frameMatrix]
  exact div_pos (gramMatrix_sq_diag_pos hW) (pow_pos (norm_pos_iff.mpr hW) 2)

/-- Lemma `lemma:dimensionality_kappa`: $D_i = \kappa_i^{-1} \|W_i\|^2$ for $W_i \neq 0$. -/
theorem featureDim_eq_norm_sq_div_rayleighQuotient {W : Matrix m n ℝ} {i : n}
    (hW : Matrix.frameCol W i ≠ 0) :
    featureDim W i = (rayleighQuotient W i)⁻¹ * ‖Matrix.frameCol W i‖ ^ 2 := by
  classical
  have hn : ‖Matrix.frameCol W i‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hW)
  rw [featureDim_eq_gram_sq_div, gramMatrix_diag_eq_norm_sq, rayleighQuotient,
    ← gramMatrix_sq_diag_eq_inner_frameMatrix, inv_div]
  field_simp

/-- Per-feature spectral weight $p_{i, e} = \|P_e W_i\|^2 / \|W_i\|^2$. -/
def spectralWeight [DecidableEq n] (W : Matrix m n ℝ) (i : n) (μ : ℝ) : ℝ :=
  ‖(inducedFrameProj W μ).toEuclideanLin (Matrix.frameCol W i)‖ ^ 2 / ‖Matrix.frameCol W i‖ ^ 2

lemma spectralWeight_def [DecidableEq n] (W : Matrix m n ℝ) (i : n) (μ : ℝ) :
    spectralWeight W i μ =
      ‖(inducedFrameProj W μ).toEuclideanLin (Matrix.frameCol W i)‖ ^ 2 /
        ‖Matrix.frameCol W i‖ ^ 2 := rfl

end RayleighAndWeights

end Papers.arxiv_2602_02224
