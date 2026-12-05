module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Depen Morwani, Alexandru Meterez, Pranav
   Nair, Sham Kakade, "Compute Efficiency and Serial Runtime Tradeoffs for Stochastic Momentum
   Methods", arXiv:2606.19179 (v1), https://arxiv.org/abs/2606.19179. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_19179.CovarianceConeSpectrum
public import PaperLib.Analysis.Normed.ComplexificationSpectrum
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Congruence, Block-Diagonal, and Symmetric/Antisymmetric Spectral Radii

This module develops the block-matrix and congruence spectral-radius identities used in the
Heavy Ball and Accelerated SGD analyses of `arXiv:2606.19179v1`:

1. `congrSymmCLM` ($S \mapsto A S A^\top$) and `gelfandRadius_congrSymmCLM_eq_sq`:
   $\rho(\mathcal{T}^{(\infty)}) = \rho(A)^2$ via realification of complex eigenvectors
   $S_0 = u u^\top + w w^\top \succeq 0$.
2. `gelfandRadius_congr_orthogonal`: orthogonal conjugation invariance of `gelfandRadius` under
   eigenbasis diagonalization.
3. `norm_toEuclideanCLM_blockDiagonal` and `gelfandRadius_blockDiagonal_toEuclideanCLM`:
   $\rho(\mathrm{blkdiag}(M_1, \dots, M_o)) = \max_i \rho(M_i)$.
4. `gelfandRadius_toEuclideanCLM_lt_iff_charpoly` and
   `gelfandRadius_toEuclideanCLM_lt_one_iff_charpoly`: Schur stability equivalence with roots of the
   complex characteristic polynomial inside the open disk.
5. `gelfandRadius_full_eq_symm_of_skew_dom`: validity of the symmetric reduction (Appendix A.2),
   showing that extending a transposition-equivariant covariance map to all $n \times n$ matrices
   does not alter its Gelfand spectral radius when the noise map vanishes on skew matrices.

## Main declarations

- `Papers.«arxiv-2606.19179».congrSymmCLM`,
  `Papers.«arxiv-2606.19179».congrSymmCLM_mapsTo_psdCone`,
  `Papers.«arxiv-2606.19179».gelfandRadius_congrSymmCLM_eq_sq`.
- `Papers.«arxiv-2606.19179».gelfandRadius_congr_orthogonal`,
  `Papers.«arxiv-2606.19179».norm_toEuclideanCLM_blockDiagonal`,
  `Papers.«arxiv-2606.19179».gelfandRadius_blockDiagonal_toEuclideanCLM`.
- `Papers.«arxiv-2606.19179».gelfandRadius_toEuclideanCLM_lt_iff_charpoly`,
  `Papers.«arxiv-2606.19179».gelfandRadius_toEuclideanCLM_lt_one_iff_charpoly`,
  `Papers.«arxiv-2606.19179».gelfandRadius_full_eq_symm_of_skew_dom`.

## Source correspondence

Compiled source `main.tex` (`arXiv:2606.19179v1`):
- Appendix A.2 (lines 758–790): validity of symmetric/antisymmetric decomposition.
- Appendix A.5 (lines 1120–1130) & Appendix B preamble (lines 1564–1585): block-diagonalization and
  $\rho(\mathcal{T}^{(\infty)}) = \rho(A)^2$.

-/

@[expose] public section

namespace Papers.arxiv_2606_19179

open Filter Metric Set Topology
open scoped Matrix MatrixOrder BigOperators

section CongruenceAndBlocks

variable {n : Type*} [Fintype n]

/-- Congruence operator `S ↦ A * S * Aᵀ` acting on `Matrix.SymmFrobenius n`. -/
noncomputable def congrSymmCLM (A : Matrix n n ℝ) :
    Matrix.SymmFrobenius n →L[ℝ] Matrix.SymmFrobenius n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun S ↦ Matrix.SymmFrobenius.ofIsSymm (A * S.toMatrix * Aᵀ) <| by
        rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
          S.transpose_toMatrix, Matrix.mul_assoc]
      map_add' := fun S₁ S₂ ↦ by
        ext i j; simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c S ↦ by
        ext i j; simp [Matrix.mul_smul, Matrix.smul_mul] }

lemma congrSymmCLM_def (A : Matrix n n ℝ) (S : Matrix.SymmFrobenius n) :
    (congrSymmCLM A S).toMatrix = A * S.toMatrix * Aᵀ := rfl

@[simp]
lemma toMatrix_congrSymmCLM (A : Matrix n n ℝ) (S : Matrix.SymmFrobenius n) :
    (congrSymmCLM A S).toMatrix = A * S.toMatrix * Aᵀ := rfl

/-- `congrSymmCLM A` preserves `ProperCone.psdCone n`. -/
theorem congrSymmCLM_mapsTo_psdCone (A : Matrix n n ℝ) :
    MapsTo (congrSymmCLM A) (ProperCone.psdCone n : Set (Matrix.SymmFrobenius n))
      (ProperCone.psdCone n : Set (Matrix.SymmFrobenius n)) := by
  intro S hS
  rw [SetLike.mem_coe, ProperCone.mem_psdCone_iff, toMatrix_congrSymmCLM]
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hS.mul_mul_conjTranspose_same A

theorem congrSymmCLM_mul (A B : Matrix n n ℝ) :
    congrSymmCLM (A * B) = (congrSymmCLM A).comp (congrSymmCLM B) := by
  ext S i j
  simp [ContinuousLinearMap.comp_apply, Matrix.transpose_mul, Matrix.mul_assoc]

variable [DecidableEq n]

theorem congrSymmCLM_pow (A : Matrix n n ℝ) (k : ℕ) :
    congrSymmCLM A ^ k = congrSymmCLM (A ^ k) := by
  induction k with
  | zero =>
    ext S i j
    simp
  | succ k ih =>
    rw [pow_succ, pow_succ, ContinuousLinearMap.mul_def, ih, ← congrSymmCLM_mul]

private lemma frobenius_norm_mul_left_le (B M : Matrix n n ℝ) :
    Real.sqrt (∑ i : n, ∑ j : n, (B * M) i j ^ 2) ≤
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) B‖ * Real.sqrt (∑ i : n, ∑ j : n, M i j ^ 2) := by
  let col : n → EuclideanSpace ℝ n := fun j ↦ WithLp.toLp 2 (fun i ↦ M i j)
  have hcol_norm : ∀ j : n, ∑ i : n, (B * M) i j ^ 2 =
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) B (col j)‖ ^ 2 := fun j ↦ by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hev : (Matrix.toEuclideanCLM (𝕜 := ℝ) B (col j)).ofLp i = (B * M) i j := by
      rw [Matrix.ofLp_toEuclideanCLM]
      simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, col]
    rw [hev, Real.norm_eq_abs, sq_abs]
  have hsum : (∑ i : n, ∑ j : n, (B * M) i j ^ 2) ≤
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) B‖ ^ 2 * (∑ i : n, ∑ j : n, M i j ^ 2) := by
    calc
      ∑ i : n, ∑ j : n, (B * M) i j ^ 2 = ∑ j : n, ∑ i : n, (B * M) i j ^ 2 := Finset.sum_comm
      _ = ∑ j : n, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) B (col j)‖ ^ 2 := by
          refine Finset.sum_congr rfl fun j _ ↦ hcol_norm j
      _ ≤ ∑ j : n, (‖Matrix.toEuclideanCLM (𝕜 := ℝ) B‖ * ‖col j‖) ^ 2 := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr
            ((Matrix.toEuclideanCLM (𝕜 := ℝ) B).le_opNorm (col j))
      _ = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) B‖ ^ 2 * ∑ j : n, ‖col j‖ ^ 2 := by
          simp_rw [mul_pow, Finset.mul_sum]
      _ = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) B‖ ^ 2 * (∑ i : n, ∑ j : n, M i j ^ 2) := by
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [EuclideanSpace.norm_sq_eq]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp [col, Real.norm_eq_abs, sq_abs]
  calc
    Real.sqrt (∑ i : n, ∑ j : n, (B * M) i j ^ 2)
        ≤ Real.sqrt (‖Matrix.toEuclideanCLM (𝕜 := ℝ) B‖ ^ 2 * (∑ i : n, ∑ j : n, M i j ^ 2)) :=
          Real.sqrt_le_sqrt hsum
    _ = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) B‖ * Real.sqrt (∑ i : n, ∑ j : n, M i j ^ 2) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

private lemma norm_congrSymmCLM_le (B : Matrix n n ℝ) :
    ‖congrSymmCLM B‖ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) B‖ ^ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (sq_nonneg _) fun S ↦ ?_
  have h1 := frobenius_norm_mul_left_le B (B * S.toMatrix)ᵀ
  have h2 := frobenius_norm_mul_left_le B S.toMatrix
  have hLHS : ‖congrSymmCLM B S‖ =
      Real.sqrt (∑ i : n, ∑ j : n, (B * (B * S.toMatrix)ᵀ) i j ^ 2) := by
    rw [Matrix.SymmFrobenius.norm_eq_sqrt_sum_sq]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have htr : (B * (B * S.toMatrix)ᵀ) i j = (congrSymmCLM B S).toMatrix j i := by
      have ht := Matrix.transpose_mul B S.toMatrix
      simp only [S.transpose_toMatrix, toMatrix_congrSymmCLM] at ht ⊢
      have hm := congrFun (congrFun (Matrix.transpose_mul (B * S.toMatrix) Bᵀ).symm j) i
      simpa [Matrix.transpose_transpose, Matrix.mul_assoc] using hm.symm
    rw [htr, (congrSymmCLM B S).toMatrix_apply_comm j i]
  have hmid : Real.sqrt (∑ i : n, ∑ j : n, (B * S.toMatrix)ᵀ i j ^ 2) =
      Real.sqrt (∑ i : n, ∑ j : n, (B * S.toMatrix) i j ^ 2) := by
    congr 1
    rw [Finset.sum_comm]
    rfl
  rw [hLHS, ← Matrix.SymmFrobenius.norm_eq_sqrt_sum_sq S] at *
  calc
    Real.sqrt (∑ i : n, ∑ j : n, (B * (B * S.toMatrix)ᵀ) i j ^ 2)
        ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) B‖ *
            Real.sqrt (∑ i : n, ∑ j : n, (B * S.toMatrix)ᵀ i j ^ 2) := h1
    _ = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) B‖ *
            Real.sqrt (∑ i : n, ∑ j : n, (B * S.toMatrix) i j ^ 2) := by rw [hmid]
    _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) B‖ *
            (‖Matrix.toEuclideanCLM (𝕜 := ℝ) B‖ * ‖S‖) := by
          gcongr
    _ = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) B‖ ^ 2 * ‖S‖ := by ring

/-- Action of `congrSymmCLM A` on a rank-one symmetric outer product `outerSelf v`. -/
@[simp]
theorem congrSymmCLM_outerSelf (A : Matrix n n ℝ) (v : EuclideanSpace ℝ n) :
    congrSymmCLM A (Matrix.SymmFrobenius.outerSelf v) =
      Matrix.SymmFrobenius.outerSelf (Matrix.toEuclideanCLM (𝕜 := ℝ) A v) := by
  ext i j
  simp only [toMatrix_congrSymmCLM, Matrix.SymmFrobenius.toMatrix_outerSelf_apply,
    Matrix.mul_apply, Matrix.transpose_apply]
  have hv : ∀ k, (Matrix.toEuclideanCLM (𝕜 := ℝ) A v).ofLp k = ∑ m : n, A k m * v.ofLp m := by
    intro k
    rw [Matrix.ofLp_toEuclideanCLM]
    simp [Matrix.mulVec, dotProduct]
  rw [hv i, hv j]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring

/-- Complex eigenvector `(u, w)` yields a nonzero PSD eigenmatrix `outerSelf u + outerSelf w` of
`congrSymmCLM A` with eigenvalue `‖μ‖ ^ 2`. -/
theorem congrSymmCLM_eigenpair_of_complex_eigenvalue (A : Matrix n n ℝ)
    {μ : ℂ} {z : TauCeti.Complexification (EuclideanSpace ℝ n)}
    (hz : z ≠ 0) (hμ : (Matrix.toEuclideanCLM (𝕜 := ℝ) A).complexify z = μ • z) :
    let S₀ := Matrix.SymmFrobenius.outerSelf z.re + Matrix.SymmFrobenius.outerSelf z.im
    S₀ ∈ (ProperCone.psdCone n : Set (Matrix.SymmFrobenius n)) ∧
      S₀ ≠ 0 ∧ congrSymmCLM A S₀ = (‖μ‖ ^ 2) • S₀ := by
  let B := Matrix.toEuclideanCLM (𝕜 := ℝ) A
  let u := z.re
  let w := z.im
  let S₀ := Matrix.SymmFrobenius.outerSelf u + Matrix.SymmFrobenius.outerSelf w
  have hS_mem : S₀ ∈ (ProperCone.psdCone n : Set (Matrix.SymmFrobenius n)) :=
    (ProperCone.psdCone n).add_mem (ProperCone.outerSelf_mem_psdCone u)
      (ProperCone.outerSelf_mem_psdCone w)
  have hS_ne : S₀ ≠ 0 := by
    intro h0
    have htr : S₀.toMatrix.trace = 0 := by rw [h0, map_zero, Matrix.trace_zero]
    have hsum : S₀.toMatrix.trace = ‖u‖ ^ 2 + ‖w‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp_rw [Real.norm_eq_abs, sq_abs]
      simp only [S₀, Matrix.trace, Matrix.diag_apply, map_add, Matrix.add_apply,
        Matrix.SymmFrobenius.toMatrix_outerSelf_apply, Finset.sum_add_distrib, sq]
    rw [hsum] at htr
    have hu0 : u = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg u, norm_nonneg w])
    have hw0 : w = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg u, norm_nonneg w])
    exact hz (TauCeti.Complexification.ext hu0 hw0)
  have hre : B u = μ.re • u - μ.im • w := by
    have h1 := congrArg TauCeti.Complexification.re hμ
    simpa [B, u, w, ContinuousLinearMap.complexify_apply_re] using h1
  have him : B w = μ.im • u + μ.re • w := by
    have h2 := congrArg TauCeti.Complexification.im hμ
    simpa [B, u, w, ContinuousLinearMap.complexify_apply_im] using h2
  have heig : congrSymmCLM A S₀ = (‖μ‖ ^ 2) • S₀ := by
    dsimp only [S₀]
    rw [map_add, congrSymmCLM_outerSelf, congrSymmCLM_outerSelf]
    ext i j
    have hui : (Matrix.toEuclideanCLM (𝕜 := ℝ) A u).ofLp i = μ.re * u.ofLp i - μ.im * w.ofLp i :=
      by simpa [B] using congrFun (congrArg WithLp.ofLp hre) i
    have hwi : (Matrix.toEuclideanCLM (𝕜 := ℝ) A w).ofLp i = μ.im * u.ofLp i + μ.re * w.ofLp i :=
      by simpa [B] using congrFun (congrArg WithLp.ofLp him) i
    have huj : (Matrix.toEuclideanCLM (𝕜 := ℝ) A u).ofLp j = μ.re * u.ofLp j - μ.im * w.ofLp j :=
      by simpa [B] using congrFun (congrArg WithLp.ofLp hre) j
    have hwj : (Matrix.toEuclideanCLM (𝕜 := ℝ) A w).ofLp j = μ.im * u.ofLp j + μ.re * w.ofLp j :=
      by simpa [B] using congrFun (congrArg WithLp.ofLp him) j
    have hnorm : ‖μ‖ ^ 2 = μ.re ^ 2 + μ.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    simp only [map_add, map_smul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.SymmFrobenius.toMatrix_outerSelf_apply]
    rw [hui, hwi, huj, hwj, hnorm]
    ring
  exact ⟨hS_mem, hS_ne, heig⟩

/-- For any real matrix `A : Matrix n n ℝ`,
`gelfandRadius (congrSymmCLM A) = gelfandRadius (Matrix.toEuclideanCLM (𝕜 := ℝ) A) ^ 2`. -/
theorem gelfandRadius_congrSymmCLM_eq_sq (A : Matrix n n ℝ) :
    gelfandRadius (congrSymmCLM A) = gelfandRadius (Matrix.toEuclideanCLM (𝕜 := ℝ) A) ^ 2 := by
  classical
  let B := Matrix.toEuclideanCLM (𝕜 := ℝ) A
  have hupper : gelfandRadius (congrSymmCLM A) ≤ gelfandRadius B ^ 2 := by
    have hpow : ∀ k : ℕ, 0 < k → ‖congrSymmCLM A ^ k‖ ^ (k : ℝ)⁻¹ ≤
        (‖B ^ k‖ ^ (k : ℝ)⁻¹) ^ 2 := fun k hk ↦ by
      rw [congrSymmCLM_pow]
      have hb : ‖congrSymmCLM (A ^ k)‖ ≤ ‖B ^ k‖ ^ 2 := by
        have hB : Matrix.toEuclideanCLM (𝕜 := ℝ) (A ^ k) = B ^ k :=
          map_pow (Matrix.toEuclideanCLM (𝕜 := ℝ)) A k
        simpa [hB] using norm_congrSymmCLM_le (A ^ k)
      have hr : (‖B ^ k‖ ^ 2) ^ (k : ℝ)⁻¹ = (‖B ^ k‖ ^ (k : ℝ)⁻¹) ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _), mul_comm,
          Real.rpow_mul (norm_nonneg _), Real.rpow_natCast]
      rw [← hr]
      exact Real.rpow_le_rpow (norm_nonneg _) hb (by positivity)
    have hlim2 : Tendsto (fun k : ℕ ↦ (‖B ^ k‖ ^ (k : ℝ)⁻¹) ^ 2) atTop
        (𝓝 (gelfandRadius B ^ 2)) :=
      (tendsto_gelfandRadius B).pow 2
    exact le_of_tendsto_of_tendsto (tendsto_gelfandRadius (congrSymmCLM A)) hlim2
      (eventually_atTop.mpr ⟨1, hpow⟩)
  refine le_antisymm hupper ?_
  by_cases hne : IsEmpty n
  · have hB0 : B = 0 := by ext v i; exact isEmptyElim i
    have hg0 : gelfandRadius B = 0 := by simp [hB0]
    rw [hg0, zero_pow two_ne_zero]
    exact gelfandRadius_nonneg _
  rw [not_isEmpty_iff] at hne
  have : Nontrivial (EuclideanSpace ℝ n) := by
    obtain ⟨i₀⟩ := hne
    refine ⟨⟨EuclideanSpace.basisFun n ℝ i₀, 0, fun h0 ↦ ?_⟩⟩
    have := congrArg (fun v : EuclideanSpace ℝ n ↦ v i₀) h0
    simp at this
  have : CompleteSpace (TauCeti.Complexification (EuclideanSpace ℝ n)) := inferInstance
  have : FiniteDimensional ℂ (TauCeti.Complexification (EuclideanSpace ℝ n)) :=
    (TauCeti.Complexification.finiteDimensional_iff _).mpr inferInstance
  have : Nontrivial (TauCeti.Complexification (EuclideanSpace ℝ n) →L[ℂ]
      TauCeti.Complexification (EuclideanSpace ℝ n)) := by
    obtain ⟨v, hv⟩ := exists_ne (0 : EuclideanSpace ℝ n)
    refine ⟨⟨1, 0, fun h0 ↦ hv ?_⟩⟩
    have := congrArg (fun f ↦ (f (TauCeti.Complexification.ofReal v)).re) h0
    simpa using this
  obtain ⟨μ, hμ_spec, hμ_norm⟩ := spectrum.exists_nnNorm_eq_spectralRadius B.complexify
  have hcomp : IsCompactOperator B := isCompactOperator_of_locallyCompactSpace_dom B
  have hg_eq : ‖μ‖ = gelfandRadius B := by
    rw [ContinuousLinearMap.spectralRadius_complexify_eq_gelfandRadius B,
      ENNReal.coe_nnreal_eq] at hμ_norm
    exact (ENNReal.ofReal_eq_ofReal_iff (norm_nonneg _) (gelfandRadius_nonneg B)).mp hμ_norm
  rcases eq_or_ne μ 0 with rfl | hμ_ne
  · rw [norm_zero] at hg_eq
    rw [← hg_eq, zero_pow two_ne_zero]
    exact gelfandRadius_nonneg _
  · have hev :=
      ContinuousLinearMap.hasEigenvalue_complexify_of_mem_spectrum_ne_zero hcomp hμ_ne hμ_spec
    obtain ⟨z, hz_mem, hz_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hev
    have hBz : B.complexify z = μ • z := by
      simpa [Module.End.mem_eigenspace_iff] using hz_mem
    let S₀ := Matrix.SymmFrobenius.outerSelf z.re + Matrix.SymmFrobenius.outerSelf z.im
    obtain ⟨_, hS_ne, hTS⟩ := congrSymmCLM_eigenpair_of_complex_eigenvalue A hz_ne hBz
    have hnorm : ‖μ‖ ^ 2 ≤ gelfandRadius (congrSymmCLM A) := by
      have hpow : ∀ k : ℕ, (congrSymmCLM A ^ k) S₀ = ((‖μ‖ ^ 2) ^ k) • S₀ := fun k ↦ by
        induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, ih,
            map_smul, hTS, smul_smul, ← pow_succ]
      have hk_le : ∀ k : ℕ, 0 < k → (‖μ‖ ^ 2) ≤ ‖congrSymmCLM A ^ k‖ ^ (k : ℝ)⁻¹ :=
        fun k hk ↦ by
          have hnorm_S : 0 < ‖S₀‖ := norm_pos_iff.mpr hS_ne
          have h1 : (‖μ‖ ^ 2) ^ k * ‖S₀‖ = ‖(congrSymmCLM A ^ k) S₀‖ := by
            rw [hpow k, norm_smul, Real.norm_of_nonneg (pow_nonneg (sq_nonneg _) k)]
          have h2 : (‖μ‖ ^ 2) ^ k ≤ ‖congrSymmCLM A ^ k‖ := by
            refine (mul_le_mul_iff_left₀ hnorm_S).mp ?_
            rw [h1]
            exact (congrSymmCLM A ^ k).le_opNorm _
          have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
          calc
            ‖μ‖ ^ 2 = ((‖μ‖ ^ 2) ^ k) ^ (k : ℝ)⁻¹ := by
              rw [← Real.rpow_natCast (‖μ‖ ^ 2) k, ← Real.rpow_mul (sq_nonneg _),
                mul_inv_cancel₀ hk_ne, Real.rpow_one]
            _ ≤ ‖congrSymmCLM A ^ k‖ ^ (k : ℝ)⁻¹ :=
              Real.rpow_le_rpow (pow_nonneg (sq_nonneg _) k) h2 (by positivity)
      exact ge_of_tendsto (tendsto_gelfandRadius (congrSymmCLM A))
        (eventually_atTop.mpr ⟨1, hk_le⟩)
    simpa [hg_eq] using hnorm

/-- Conjugating an operator `T : Matrix.SymmFrobenius n →L[ℝ] Matrix.SymmFrobenius n` by an
orthogonal matrix `Q` (`Qᵀ * Q = 1` and `Q * Qᵀ = 1`) preserves `gelfandRadius`. -/
theorem gelfandRadius_congr_orthogonal {Q : Matrix n n ℝ} (hQtQ : Qᵀ * Q = 1) (hQQt : Q * Qᵀ = 1)
    {T₁ T₂ : Matrix.SymmFrobenius n →L[ℝ] Matrix.SymmFrobenius n}
    (hconj : ∀ S : Matrix.SymmFrobenius n,
      congrSymmCLM Qᵀ (T₁ S) = T₂ (congrSymmCLM Qᵀ S)) :
    gelfandRadius T₁ = gelfandRadius T₂ := by
  have hcomp : congrSymmCLM Qᵀ ∘L T₁ = T₂ ∘L congrSymmCLM Qᵀ := by
    ext S i j; exact congrFun (congrFun (congrArg Matrix.SymmFrobenius.toMatrix (hconj S)) i) j
  have hL : congrSymmCLM Q * congrSymmCLM Qᵀ = 1 := by
    change (congrSymmCLM Q).comp (congrSymmCLM Qᵀ) = 1
    rw [← congrSymmCLM_mul, hQQt]
    ext S i j; simp
  have hR : congrSymmCLM Qᵀ * congrSymmCLM Q = 1 := by
    change (congrSymmCLM Qᵀ).comp (congrSymmCLM Q) = 1
    rw [← congrSymmCLM_mul, hQtQ]
    ext S i j; simp
  have hpow : ∀ k : ℕ, congrSymmCLM Qᵀ * T₁ ^ k * congrSymmCLM Q = T₂ ^ k := fun k ↦ by
    induction k with
    | zero => simpa using hR
    | succ k ih =>
      calc
        congrSymmCLM Qᵀ * T₁ ^ (k + 1) * congrSymmCLM Q
            = (congrSymmCLM Qᵀ * T₁) * (T₁ ^ k * congrSymmCLM Q) := by
              rw [pow_succ']; simp only [mul_assoc]
        _ = (T₂ * congrSymmCLM Qᵀ) * (T₁ ^ k * congrSymmCLM Q) := by
              rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def, hcomp]; rfl
        _ = T₂ * (congrSymmCLM Qᵀ * T₁ ^ k * congrSymmCLM Q) := by simp only [mul_assoc]
        _ = T₂ * T₂ ^ k := by rw [ih]
        _ = T₂ ^ (k + 1) := (pow_succ' T₂ k).symm
  have hpow1 : ∀ k : ℕ, T₁ ^ k = congrSymmCLM Q * T₂ ^ k * congrSymmCLM Qᵀ := fun k ↦ by
    calc
      T₁ ^ k = 1 * T₁ ^ k * 1 := by simp
      _ = (congrSymmCLM Q * congrSymmCLM Qᵀ) * T₁ ^ k * (congrSymmCLM Q * congrSymmCLM Qᵀ) := by
            rw [hL]
      _ = congrSymmCLM Q * (congrSymmCLM Qᵀ * T₁ ^ k * congrSymmCLM Q) * congrSymmCLM Qᵀ := by
            simp only [mul_assoc]
      _ = congrSymmCLM Q * T₂ ^ k * congrSymmCLM Qᵀ := by rw [hpow k]
  let c₁ := ‖congrSymmCLM Qᵀ‖ * ‖congrSymmCLM Q‖ + 1
  let c₂ := ‖congrSymmCLM Q‖ * ‖congrSymmCLM Qᵀ‖ + 1
  have hc₁ : 0 < c₁ := by positivity
  have hc₂ : 0 < c₂ := by positivity
  have h12 : gelfandRadius T₁ ≤ gelfandRadius T₂ := by
    have hnorm : ∀ k : ℕ, 0 < k →
        ‖T₁ ^ k‖ ^ (k : ℝ)⁻¹ ≤ c₂ ^ (k : ℝ)⁻¹ * ‖T₂ ^ k‖ ^ (k : ℝ)⁻¹ := fun k hk ↦ by
      have hb : ‖T₁ ^ k‖ ≤ c₂ * ‖T₂ ^ k‖ := by
        calc
          ‖T₁ ^ k‖ = ‖congrSymmCLM Q * T₂ ^ k * congrSymmCLM Qᵀ‖ := by rw [hpow1 k]
          _ ≤ ‖congrSymmCLM Q‖ * ‖T₂ ^ k‖ * ‖congrSymmCLM Qᵀ‖ :=
              (ContinuousLinearMap.opNorm_comp_le _ _).trans
                (mul_le_mul_of_nonneg_right
                  (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
          _ = (‖congrSymmCLM Q‖ * ‖congrSymmCLM Qᵀ‖) * ‖T₂ ^ k‖ := by ring
          _ ≤ c₂ * ‖T₂ ^ k‖ := by gcongr; linarith
      calc
        ‖T₁ ^ k‖ ^ (k : ℝ)⁻¹ ≤ (c₂ * ‖T₂ ^ k‖) ^ (k : ℝ)⁻¹ :=
            Real.rpow_le_rpow (norm_nonneg _) hb (by positivity)
        _ = c₂ ^ (k : ℝ)⁻¹ * ‖T₂ ^ k‖ ^ (k : ℝ)⁻¹ :=
            Real.mul_rpow hc₂.le (norm_nonneg _)
    have hlim_c : Tendsto (fun k : ℕ ↦ c₂ ^ (k : ℝ)⁻¹) atTop (𝓝 1) := by
      have h0 := (Real.continuous_const_rpow hc₂.ne').tendsto' 0 1 (Real.rpow_zero c₂)
      exact h0.comp tendsto_inv_atTop_nhds_zero_nat
    have hlim_rhs : Tendsto (fun k : ℕ ↦ c₂ ^ (k : ℝ)⁻¹ * ‖T₂ ^ k‖ ^ (k : ℝ)⁻¹) atTop
        (𝓝 (1 * gelfandRadius T₂)) := hlim_c.mul (tendsto_gelfandRadius T₂)
    rw [one_mul] at hlim_rhs
    exact le_of_tendsto_of_tendsto (tendsto_gelfandRadius T₁) hlim_rhs
      (eventually_atTop.mpr ⟨1, hnorm⟩)
  have h21 : gelfandRadius T₂ ≤ gelfandRadius T₁ := by
    have hnorm : ∀ k : ℕ, 0 < k →
        ‖T₂ ^ k‖ ^ (k : ℝ)⁻¹ ≤ c₁ ^ (k : ℝ)⁻¹ * ‖T₁ ^ k‖ ^ (k : ℝ)⁻¹ := fun k hk ↦ by
      have hb : ‖T₂ ^ k‖ ≤ c₁ * ‖T₁ ^ k‖ := by
        calc
          ‖T₂ ^ k‖ = ‖congrSymmCLM Qᵀ * T₁ ^ k * congrSymmCLM Q‖ := by rw [← hpow k]
          _ ≤ ‖congrSymmCLM Qᵀ‖ * ‖T₁ ^ k‖ * ‖congrSymmCLM Q‖ :=
              (ContinuousLinearMap.opNorm_comp_le _ _).trans
                (mul_le_mul_of_nonneg_right
                  (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
          _ = (‖congrSymmCLM Qᵀ‖ * ‖congrSymmCLM Q‖) * ‖T₁ ^ k‖ := by ring
          _ ≤ c₁ * ‖T₁ ^ k‖ := by gcongr; linarith
      calc
        ‖T₂ ^ k‖ ^ (k : ℝ)⁻¹ ≤ (c₁ * ‖T₁ ^ k‖) ^ (k : ℝ)⁻¹ :=
            Real.rpow_le_rpow (norm_nonneg _) hb (by positivity)
        _ = c₁ ^ (k : ℝ)⁻¹ * ‖T₁ ^ k‖ ^ (k : ℝ)⁻¹ :=
            Real.mul_rpow hc₁.le (norm_nonneg _)
    have hlim_c : Tendsto (fun k : ℕ ↦ c₁ ^ (k : ℝ)⁻¹) atTop (𝓝 1) := by
      have h0 := (Real.continuous_const_rpow hc₁.ne').tendsto' 0 1 (Real.rpow_zero c₁)
      exact h0.comp tendsto_inv_atTop_nhds_zero_nat
    have hlim_rhs : Tendsto (fun k : ℕ ↦ c₁ ^ (k : ℝ)⁻¹ * ‖T₁ ^ k‖ ^ (k : ℝ)⁻¹) atTop
        (𝓝 (1 * gelfandRadius T₁)) := hlim_c.mul (tendsto_gelfandRadius T₁)
    rw [one_mul] at hlim_rhs
    exact le_of_tendsto_of_tendsto (tendsto_gelfandRadius T₂) hlim_rhs
      (eventually_atTop.mpr ⟨1, hnorm⟩)
  exact le_antisymm h12 h21

/-- Operator norm of a block-diagonal matrix equals the supremum of the block operator norms. -/
theorem norm_toEuclideanCLM_blockDiagonal {m o : Type*} [Fintype m] [Fintype o]
    [DecidableEq m] [DecidableEq o] [Nonempty o] (M : o → Matrix m m ℝ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.blockDiagonal M)‖ =
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (M i)‖) := by
  let S := Finset.univ.sup' Finset.univ_nonempty
    (fun i : o ↦ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (M i)‖)
  have hS_nonneg : 0 ≤ S :=
    le_trans (norm_nonneg _) (Finset.le_sup' (fun i ↦ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (M i)‖)
      (Finset.mem_univ (Classical.arbitrary o)))
  let hslice : EuclideanSpace ℝ (m × o) → o → EuclideanSpace ℝ m :=
    fun v k ↦ WithLp.toLp 2 (fun i ↦ v.ofLp (i, k))
  have happly : ∀ (v : EuclideanSpace ℝ (m × o)) (i : m) (k : o),
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.blockDiagonal M) v).ofLp (i, k) =
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (M k) (hslice v k)).ofLp i := fun v i k ↦ by
    rw [Matrix.ofLp_toEuclideanCLM, Matrix.ofLp_toEuclideanCLM]
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.blockDiagonal_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [hslice]
  have hupper : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.blockDiagonal M)‖ ≤ S := by
    refine ContinuousLinearMap.opNorm_le_bound _ hS_nonneg fun v ↦ ?_
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hS_nonneg (norm_nonneg v))).mp ?_
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    calc
      ∑ p : m × o, ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.blockDiagonal M) v).ofLp p‖ ^ 2
          = ∑ k : o, ∑ i : m,
              ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) (M k) (hslice v k)).ofLp i‖ ^ 2 := by
            rw [Fintype.sum_prod_type, Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
            rw [happly]
      _ = ∑ k : o, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (M k) (hslice v k)‖ ^ 2 := by
            refine Finset.sum_congr rfl fun k _ ↦ (EuclideanSpace.norm_sq_eq _).symm
      _ ≤ ∑ k : o, (‖Matrix.toEuclideanCLM (𝕜 := ℝ) (M k)‖ * ‖hslice v k‖) ^ 2 := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr
              ((Matrix.toEuclideanCLM (𝕜 := ℝ) (M k)).le_opNorm _)
      _ ≤ ∑ k : o, (S * ‖hslice v k‖) ^ 2 := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            have hk : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (M k)‖ ≤ S :=
              Finset.le_sup' (fun j ↦ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (M j)‖) (Finset.mem_univ k)
            gcongr
      _ = S ^ 2 * ∑ k : o, ‖hslice v k‖ ^ 2 := by
            simp_rw [mul_pow, ← Finset.mul_sum]
      _ = S ^ 2 * ∑ p : m × o, ‖v.ofLp p‖ ^ 2 := by
            congr 1
            rw [Fintype.sum_prod_type, Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [EuclideanSpace.norm_sq_eq (hslice v k)]
  have hlower : S ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.blockDiagonal M)‖ := by
    refine Finset.sup'_le _ _ fun k _ ↦ ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun u ↦ ?_
    let v : EuclideanSpace ℝ (m × o) := WithLp.toLp 2 (fun p ↦ if p.2 = k then u.ofLp p.1 else 0)
    have hv_norm : ‖v‖ = ‖u‖ := by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type,
        Finset.sum_comm]
      have hterm : ∀ r : o,
          (∑ i : m, ‖v.ofLp (i, r)‖ ^ 2) = if r = k then ∑ i : m, ‖u.ofLp i‖ ^ 2 else 0 :=
        fun r ↦ by
          by_cases hr : r = k <;> simp [v, hr]
      simp_rw [hterm]
      simp
    have hv_img : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (M k) u‖ ≤
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.blockDiagonal M) v‖ := by
      refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type,
        Finset.sum_comm]
      have hk_slice : hslice v k = u := by
        ext i; simp [hslice, v]
      have hk_le : ∑ i : m, ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) (M k) u).ofLp i‖ ^ 2 ≤
          ∑ r : o, ∑ i : m,
            ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.blockDiagonal M) v).ofLp (i, r)‖ ^ 2 := by
        refine (Finset.single_le_sum (f := fun r ↦ ∑ i : m,
            ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.blockDiagonal M) v).ofLp (i, r)‖ ^ 2)
          (fun r _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)).trans_eq' ?_
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [happly, hk_slice]
      exact hk_le
    calc
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (M k) u‖
          ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.blockDiagonal M) v‖ := hv_img
      _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.blockDiagonal M)‖ * ‖v‖ :=
          (Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.blockDiagonal M)).le_opNorm v
      _ = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.blockDiagonal M)‖ * ‖u‖ := by rw [hv_norm]
  exact le_antisymm hupper hlower

/-- The Gelfand spectral radius of a block-diagonal matrix equals the maximum of the Gelfand
spectral radii of its blocks. -/
theorem gelfandRadius_blockDiagonal_toEuclideanCLM {m o : Type*} [Fintype m] [Fintype o]
    [DecidableEq m] [DecidableEq o] [Nonempty o] (M : o → Matrix m m ℝ) :
    gelfandRadius (Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.blockDiagonal M)) =
      Finset.univ.sup' Finset.univ_nonempty
        (fun i ↦ gelfandRadius (Matrix.toEuclideanCLM (𝕜 := ℝ) (M i))) := by
  let B := Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.blockDiagonal M)
  let Bi : o → EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ m :=
    fun i ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (M i)
  have hlower : Finset.univ.sup' Finset.univ_nonempty (fun i ↦ gelfandRadius (Bi i)) ≤
      gelfandRadius B := by
    refine Finset.sup'_le _ _ fun i _ ↦ ?_
    refine le_of_tendsto_of_tendsto (tendsto_gelfandRadius (Bi i)) (tendsto_gelfandRadius B) ?_
    refine eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩
    have hpow_block : B ^ k = Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.blockDiagonal (M ^ k)) := by
      rw [← map_pow (Matrix.toEuclideanCLM (𝕜 := ℝ)) (Matrix.blockDiagonal M) k,
        ← Matrix.blockDiagonal_pow M k]
    have hpow_i : Bi i ^ k = Matrix.toEuclideanCLM (𝕜 := ℝ) ((M ^ k) i) := by
      rw [← map_pow (Matrix.toEuclideanCLM (𝕜 := ℝ)) (M i) k, Pi.pow_apply M k i]
    have hnorm_le : ‖Bi i ^ k‖ ≤ ‖B ^ k‖ := by
      rw [hpow_block, hpow_i, norm_toEuclideanCLM_blockDiagonal]
      exact Finset.le_sup' (fun j ↦ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) ((M ^ k) j)‖)
        (Finset.mem_univ i)
    exact Real.rpow_le_rpow (norm_nonneg _) hnorm_le (by positivity)
  have hupper : gelfandRadius B ≤
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ gelfandRadius (Bi i)) := by
    let S := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ gelfandRadius (Bi i))
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    have hε2 : 0 < ε / 2 := half_pos hε
    have hev_i : ∀ i : o, ∀ᶠ k : ℕ in atTop, ‖Bi i ^ k‖ ^ (k : ℝ)⁻¹ < S + ε / 2 := fun i ↦ by
      have hlt : gelfandRadius (Bi i) < S + ε / 2 :=
        (Finset.le_sup' (fun j ↦ gelfandRadius (Bi j)) (Finset.mem_univ i)).trans_lt (by linarith)
      exact (tendsto_gelfandRadius (Bi i)).eventually (gt_mem_nhds hlt)
    have hev_all : ∀ᶠ k : ℕ in atTop, ∀ i : o, ‖Bi i ^ k‖ ^ (k : ℝ)⁻¹ < S + ε / 2 :=
      eventually_all.mpr hev_i
    have hbound : gelfandRadius B ≤ S + ε / 2 := by
      refine le_of_tendsto (tendsto_gelfandRadius B) ?_
      filter_upwards [hev_all, eventually_ge_atTop 1] with k hk hk1
      have hpow_block : B ^ k = Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.blockDiagonal (M ^ k)) := by
        rw [← map_pow (Matrix.toEuclideanCLM (𝕜 := ℝ)) (Matrix.blockDiagonal M) k,
          ← Matrix.blockDiagonal_pow M k]
      rw [hpow_block, norm_toEuclideanCLM_blockDiagonal]
      have hfin : Finset.univ.sup' Finset.univ_nonempty
          (fun i ↦ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) ((M ^ k) i)‖) ≤ (S + ε / 2) ^ k := by
        refine Finset.sup'_le _ _ fun i _ ↦ ?_
        have hlt := hk i
        have hBi : Bi i ^ k = Matrix.toEuclideanCLM (𝕜 := ℝ) ((M ^ k) i) := by
          rw [← map_pow (Matrix.toEuclideanCLM (𝕜 := ℝ)) (M i) k, Pi.pow_apply M k i]
        rw [← hBi]
        have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
        have hr_le : ‖Bi i ^ k‖ ^ (k : ℝ)⁻¹ ≤ S + ε / 2 := hlt.le
        have := Real.rpow_le_rpow (by positivity) hr_le hk_pos.le
        rwa [← Real.rpow_mul (norm_nonneg _), inv_mul_cancel₀ hk_pos.ne', Real.rpow_one,
          Real.rpow_natCast] at this
      have hS_nn : 0 ≤ S + ε / 2 := by
        have := le_trans (gelfandRadius_nonneg (Bi (Classical.arbitrary o)))
          (Finset.le_sup' (fun j ↦ gelfandRadius (Bi j))
            (Finset.mem_univ (Classical.arbitrary o)))
        linarith
      calc
        (Finset.univ.sup' Finset.univ_nonempty
            (fun i ↦ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) ((M ^ k) i)‖)) ^ (k : ℝ)⁻¹
            ≤ ((S + ε / 2) ^ k) ^ (k : ℝ)⁻¹ :=
              Real.rpow_le_rpow (le_trans (norm_nonneg _) (Finset.le_sup'
                (fun j ↦ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) ((M ^ k) j)‖)
                (Finset.mem_univ (Classical.arbitrary o)))) hfin (by positivity)
        _ = S + ε / 2 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hS_nn, mul_inv_cancel₀
              (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hk1)), Real.rpow_one]
    exact hbound.trans_lt (by linarith)
  exact le_antisymm hupper hlower

/-- Spectrum/characteristic-polynomial threshold equivalence for `gelfandRadius` of a real
matrix `A`: for any `r > 0`, `gelfandRadius (Matrix.toEuclideanCLM (𝕜 := ℝ) A) < r` iff every
complex root `μ` of `(A.map Complex.ofReal).charpoly` satisfies `‖μ‖ < r`. -/
theorem gelfandRadius_toEuclideanCLM_lt_iff_charpoly [Nonempty n] (A : Matrix n n ℝ)
    {r : ℝ} (hr : 0 < r) :
    gelfandRadius (Matrix.toEuclideanCLM (𝕜 := ℝ) A) < r ↔
      ∀ μ : ℂ, (A.map Complex.ofReal).charpoly.IsRoot μ → ‖μ‖ < r := by
  classical
  let B := Matrix.toEuclideanCLM (𝕜 := ℝ) A
  let AC : Matrix n n ℂ := A.map Complex.ofReal
  constructor
  · intro hg μ hroot
    rw [Polynomial.IsRoot, Matrix.eval_charpoly] at hroot
    obtain ⟨v, hv_ne, hv_eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hroot
    have hAv : AC *ᵥ v = μ • v := by
      ext i
      have hi := congrFun hv_eq i
      simp only [Matrix.sub_mulVec, Pi.sub_apply, Matrix.scalar_apply, Matrix.mulVec_diagonal,
        Pi.zero_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
      exact sub_eq_zero.mp hi |>.symm
    let z : TauCeti.Complexification (EuclideanSpace ℝ n) :=
      ⟨WithLp.toLp 2 (fun i ↦ (v i).re), WithLp.toLp 2 (fun i ↦ (v i).im)⟩
    have hz_ne : z ≠ 0 := by
      intro h0
      apply hv_ne
      ext i
      apply Complex.ext
      · have hre := congrArg (fun w : TauCeti.Complexification (EuclideanSpace ℝ n) ↦
            w.re.ofLp i) h0
        simpa [z] using hre
      · have him := congrArg (fun w : TauCeti.Complexification (EuclideanSpace ℝ n) ↦
            w.im.ofLp i) h0
        simpa [z] using him
    have hBz : B.complexify z = μ • z := by
      apply TauCeti.Complexification.ext
      · apply WithLp.ofLp_injective 2
        ext i
        have hAi : (B z.re).ofLp i = ∑ j : n, A i j * (v j).re := by
          rw [Matrix.ofLp_toEuclideanCLM]
          simp [Matrix.mulVec, dotProduct, z]
        have hre_av : (μ * v i).re = ((AC *ᵥ v) i).re := by
          have := congrArg Complex.re (congrFun hAv i).symm
          simpa using this
        have hsum_re : ((AC *ᵥ v) i).re = ∑ j : n, A i j * (v j).re := by
          simp [AC, Matrix.mulVec, dotProduct, Complex.re_sum]
        rw [ContinuousLinearMap.complexify_apply_re, TauCeti.Complexification.smul_re,
          PiLp.sub_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul, hAi,
          ← hsum_re, ← hre_av, Complex.mul_re]
      · apply WithLp.ofLp_injective 2
        ext i
        have hAi : (B z.im).ofLp i = ∑ j : n, A i j * (v j).im := by
          rw [Matrix.ofLp_toEuclideanCLM]
          simp [Matrix.mulVec, dotProduct, z]
        have him_av : (μ * v i).im = ((AC *ᵥ v) i).im := by
          have := congrArg Complex.im (congrFun hAv i).symm
          simpa using this
        have hsum_im : ((AC *ᵥ v) i).im = ∑ j : n, A i j * (v j).im := by
          simp [AC, Matrix.mulVec, dotProduct, Complex.im_sum]
        rw [ContinuousLinearMap.complexify_apply_im, TauCeti.Complexification.smul_im,
          PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul, hAi,
          ← hsum_im, ← him_av, Complex.mul_im]
        simp only [z]
        ring
    exact (ContinuousLinearMap.norm_le_gelfandRadius_of_eigenvalue_complexify hz_ne hBz).trans_lt hg
  · intro hall
    have : Nontrivial (EuclideanSpace ℝ n) := by
      obtain ⟨i₀⟩ := ‹Nonempty n›
      refine ⟨⟨EuclideanSpace.basisFun n ℝ i₀, 0, fun h0 ↦ ?_⟩⟩
      have := congrArg (fun v : EuclideanSpace ℝ n ↦ v i₀) h0
      simp at this
    have : CompleteSpace (TauCeti.Complexification (EuclideanSpace ℝ n)) := inferInstance
    have : FiniteDimensional ℂ (TauCeti.Complexification (EuclideanSpace ℝ n)) :=
      (TauCeti.Complexification.finiteDimensional_iff _).mpr inferInstance
    have : Nontrivial (TauCeti.Complexification (EuclideanSpace ℝ n) →L[ℂ]
        TauCeti.Complexification (EuclideanSpace ℝ n)) := by
      obtain ⟨v, hv⟩ := exists_ne (0 : EuclideanSpace ℝ n)
      refine ⟨⟨1, 0, fun h0 ↦ hv ?_⟩⟩
      have := congrArg (fun f ↦ (f (TauCeti.Complexification.ofReal v)).re) h0
      simpa using this
    obtain ⟨μ, hμ_spec, hμ_norm⟩ := spectrum.exists_nnNorm_eq_spectralRadius B.complexify
    have hcomp : IsCompactOperator B := isCompactOperator_of_locallyCompactSpace_dom B
    have hg_eq : ‖μ‖ = gelfandRadius B := by
      rw [ContinuousLinearMap.spectralRadius_complexify_eq_gelfandRadius B,
        ENNReal.coe_nnreal_eq] at hμ_norm
      exact (ENNReal.ofReal_eq_ofReal_iff (norm_nonneg _) (gelfandRadius_nonneg B)).mp hμ_norm
    rcases eq_or_ne μ 0 with rfl | hμ_ne
    · rw [← hg_eq, norm_zero]; exact hr
    · have hev :=
        ContinuousLinearMap.hasEigenvalue_complexify_of_mem_spectrum_ne_zero hcomp hμ_ne hμ_spec
      obtain ⟨z, hz_mem, hz_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hev
      have hBz : B.complexify z = μ • z := by
        simpa [Module.End.mem_eigenspace_iff] using hz_mem
      have hre : B z.re = μ.re • z.re - μ.im • z.im := by
        simpa [ContinuousLinearMap.complexify_apply_re] using
          congrArg TauCeti.Complexification.re hBz
      have him : B z.im = μ.im • z.re + μ.re • z.im := by
        simpa [ContinuousLinearMap.complexify_apply_im] using
          congrArg TauCeti.Complexification.im hBz
      let v : n → ℂ := fun i ↦ (z.re.ofLp i : ℂ) + Complex.I * (z.im.ofLp i : ℂ)
      have hv_ne : v ≠ 0 := by
        intro h0
        apply hz_ne
        apply TauCeti.Complexification.ext <;> apply WithLp.ofLp_injective 2 <;> ext i
        · have := congrArg Complex.re (congrFun h0 i)
          simpa [v] using this
        · have := congrArg Complex.im (congrFun h0 i)
          simpa [v] using this
      have hAv : (Matrix.scalar n μ - AC) *ᵥ v = 0 := by
        ext i
        have hre_i := congrFun (congrArg WithLp.ofLp hre) i
        have him_i := congrFun (congrArg WithLp.ofLp him) i
        rw [Matrix.ofLp_toEuclideanCLM] at hre_i him_i
        have hsum_re : ((AC *ᵥ v) i).re = μ.re * z.re.ofLp i - μ.im * z.im.ofLp i := by
          simpa [AC, Matrix.mulVec, dotProduct, Complex.re_sum, v] using hre_i
        have hsum_im : ((AC *ᵥ v) i).im = μ.im * z.re.ofLp i + μ.re * z.im.ofLp i := by
          simpa [AC, Matrix.mulVec, dotProduct, Complex.im_sum, v] using him_i
        have heq : (AC *ᵥ v) i = μ * v i := by
          apply Complex.ext
          · rw [hsum_re, Complex.mul_re]; simp [v]
          · rw [hsum_im, Complex.mul_im]; simp [v]; ring
        simp only [Matrix.sub_mulVec, Pi.sub_apply, Matrix.scalar_apply, Matrix.mulVec_diagonal,
          Pi.zero_apply]
        exact sub_eq_zero.mpr heq.symm
      have hdet : (Matrix.scalar n μ - AC).det = 0 :=
        Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv_ne, hAv⟩
      have hroot : AC.charpoly.IsRoot μ := by
        rwa [Polynomial.IsRoot, Matrix.eval_charpoly]
      exact hg_eq ▸ hall μ hroot

/-- Specialization at `r = 1`: `gelfandRadius (Matrix.toEuclideanCLM (𝕜 := ℝ) A) < 1` iff all
complex eigenvalues of `A` lie in the open unit disk. -/
theorem gelfandRadius_toEuclideanCLM_lt_one_iff_charpoly [Nonempty n] (A : Matrix n n ℝ) :
    gelfandRadius (Matrix.toEuclideanCLM (𝕜 := ℝ) A) < 1 ↔
      ∀ μ : ℂ, (A.map Complex.ofReal).charpoly.IsRoot μ → ‖μ‖ < 1 :=
  gelfandRadius_toEuclideanCLM_lt_iff_charpoly A zero_lt_one

open scoped Matrix.Norms.L2Operator in
/-- Symmetric reduction of matrix-space operators: if `Tfull` acts on all real `n × n` matrices,
restricts to `Tsymm` on `Matrix.SymmFrobenius n`, agrees with `K ↦ A * K * Aᵀ` on skew matrices
(`Kᵀ = -K`), and `gelfandRadius (Matrix.toEuclideanCLM (𝕜 := ℝ) A) ^ 2 ≤ gelfandRadius Tsymm`,
then `gelfandRadius Tfull = gelfandRadius Tsymm`. -/
theorem gelfandRadius_full_eq_symm_of_skew_dom [Nonempty n] (A : Matrix n n ℝ)
    (Tfull : Matrix n n ℝ →L[ℝ] Matrix n n ℝ)
    (Tsymm : Matrix.SymmFrobenius n →L[ℝ] Matrix.SymmFrobenius n)
    (hres : ∀ S : Matrix.SymmFrobenius n, (Tsymm S).toMatrix = Tfull S.toMatrix)
    (hskew : ∀ K : Matrix n n ℝ, Kᵀ = -K → Tfull K = A * K * Aᵀ)
    (hsymm_dom : gelfandRadius (Matrix.toEuclideanCLM (𝕜 := ℝ) A) ^ 2 ≤ gelfandRadius Tsymm) :
    gelfandRadius Tfull = gelfandRadius Tsymm := by
  let N : ℝ := (Fintype.card n : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hS_le : ∀ S : Matrix.SymmFrobenius n, ‖S.toMatrix‖ ≤ ‖S‖ := fun S ↦ by
    rw [Matrix.cstar_norm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg S) fun v ↦ ?_
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg S) (norm_nonneg v))).mp ?_
    rw [mul_pow, Matrix.SymmFrobenius.norm_sq_eq_sum_sq, EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    calc
      ∑ i : n, ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) S.toMatrix v).ofLp i‖ ^ 2
          = ∑ i : n, (∑ j : n, S.toMatrix i j * v.ofLp j) ^ 2 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Matrix.ofLp_toEuclideanCLM, Real.norm_eq_abs, sq_abs]
            simp [Matrix.mulVec, dotProduct]
      _ ≤ ∑ i : n, (∑ j : n, S.toMatrix i j ^ 2) * (∑ j : n, v.ofLp j ^ 2) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ S.toMatrix i j)
              (fun j ↦ v.ofLp j)
      _ = (∑ i : n, ∑ j : n, S.toMatrix i j ^ 2) * ∑ j : n, ‖v.ofLp j‖ ^ 2 := by
            rw [← Finset.sum_mul]
            congr 1
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Real.norm_eq_abs, sq_abs]
  have hB_entry : ∀ (B : Matrix n n ℝ) (i j : n), |B i j| ≤ ‖B‖ := fun B i j ↦ by
    rw [Matrix.cstar_norm_def]
    let e := EuclideanSpace.basisFun n ℝ j
    have he_norm : ‖e‖ = 1 := (EuclideanSpace.basisFun n ℝ).norm_eq_one j
    have hij : |B i j| = |(Matrix.toEuclideanCLM (𝕜 := ℝ) B e).ofLp i| := by
      rw [Matrix.ofLp_toEuclideanCLM]
      simp [e, Matrix.mulVec, dotProduct]
    have hcoord : |(Matrix.toEuclideanCLM (𝕜 := ℝ) B e).ofLp i| ≤
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) B e‖ := by
      refine (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp ?_
      rw [sq_abs, EuclideanSpace.norm_sq_eq]
      have hle := Finset.single_le_sum
        (f := fun k : n ↦ ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) B e).ofLp k‖ ^ 2)
        (fun k _ ↦ sq_nonneg _) (Finset.mem_univ i)
      simpa [Real.norm_eq_abs, sq_abs] using hle
    exact hij.symm ▸ hcoord.trans (((Matrix.toEuclideanCLM (𝕜 := ℝ) B).le_opNorm e).trans_eq
      (by rw [he_norm, mul_one]))
  have hS_ge : ∀ S : Matrix.SymmFrobenius n, ‖S‖ ≤ N * ‖S.toMatrix‖ := fun S ↦ by
    rw [Matrix.SymmFrobenius.norm_eq_sqrt_sum_sq]
    refine Real.sqrt_le_iff.mpr ⟨mul_nonneg hN_pos.le (norm_nonneg _), ?_⟩
    have hterm : ∀ i j : n, S.toMatrix i j ^ 2 ≤ ‖S.toMatrix‖ ^ 2 := fun i j ↦ by
      rw [← sq_abs (S.toMatrix i j)]
      exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr (hB_entry S.toMatrix i j)
    calc
      ∑ i : n, ∑ j : n, S.toMatrix i j ^ 2
          ≤ ∑ _i : n, ∑ _j : n, ‖S.toMatrix‖ ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm i j
      _ = (N * ‖S.toMatrix‖) ^ 2 := by
            simp [N, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have hpow_res : ∀ (k : ℕ) (S : Matrix.SymmFrobenius n),
      ((Tsymm ^ k) S).toMatrix = (Tfull ^ k) S.toMatrix := fun k S ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, hres, ih]
  have hpow_skew : ∀ (k : ℕ) (K : Matrix n n ℝ), Kᵀ = -K →
      (Tfull ^ k) K = A ^ k * K * (A ^ k)ᵀ := fun k ↦ by
    induction k with
    | zero => intro K _; simp
    | succ k ih =>
      intro K hK
      have hK' : (A ^ k * K * (A ^ k)ᵀ)ᵀ = -(A ^ k * K * (A ^ k)ᵀ) := by
        rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hK]
        simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
      rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, ih K hK,
        hskew _ hK', pow_succ' A k, Matrix.transpose_mul]
      simp only [Matrix.mul_assoc]
  have hsymm_le : gelfandRadius Tsymm ≤ gelfandRadius Tfull := by
    have hk_le : ∀ k : ℕ, 0 < k →
        ‖Tsymm ^ k‖ ^ (k : ℝ)⁻¹ ≤ N ^ (k : ℝ)⁻¹ * ‖Tfull ^ k‖ ^ (k : ℝ)⁻¹ := fun k hk ↦ by
      have hop : ‖Tsymm ^ k‖ ≤ N * ‖Tfull ^ k‖ := by
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun S ↦ ?_
        calc
          ‖(Tsymm ^ k) S‖ ≤ N * ‖((Tsymm ^ k) S).toMatrix‖ := hS_ge _
          _ = N * ‖(Tfull ^ k) S.toMatrix‖ := by rw [hpow_res]
          _ ≤ N * (‖Tfull ^ k‖ * ‖S.toMatrix‖) :=
              mul_le_mul_of_nonneg_left ((Tfull ^ k).le_opNorm _) hN_pos.le
          _ ≤ N * (‖Tfull ^ k‖ * ‖S‖) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (hS_le S) (norm_nonneg _)) hN_pos.le
          _ = N * ‖Tfull ^ k‖ * ‖S‖ := by ring
      calc
        ‖Tsymm ^ k‖ ^ (k : ℝ)⁻¹ ≤ (N * ‖Tfull ^ k‖) ^ (k : ℝ)⁻¹ :=
          Real.rpow_le_rpow (norm_nonneg _) hop (by positivity)
        _ = N ^ (k : ℝ)⁻¹ * ‖Tfull ^ k‖ ^ (k : ℝ)⁻¹ :=
          Real.mul_rpow hN_pos.le (norm_nonneg _)
    have hlim_N : Tendsto (fun k : ℕ ↦ N ^ (k : ℝ)⁻¹) atTop (𝓝 1) :=
      ((Real.continuous_const_rpow hN_pos.ne').tendsto' 0 1 (Real.rpow_zero N)).comp
        tendsto_inv_atTop_nhds_zero_nat
    have hlim_rhs : Tendsto (fun k : ℕ ↦ N ^ (k : ℝ)⁻¹ * ‖Tfull ^ k‖ ^ (k : ℝ)⁻¹) atTop
        (𝓝 (1 * gelfandRadius Tfull)) := hlim_N.mul (tendsto_gelfandRadius Tfull)
    rw [one_mul] at hlim_rhs
    exact le_of_tendsto_of_tendsto (tendsto_gelfandRadius Tsymm) hlim_rhs
      (eventually_atTop.mpr ⟨1, hk_le⟩)
  have hfull_le : gelfandRadius Tfull ≤ gelfandRadius Tsymm := by
    let BA := Matrix.toEuclideanCLM (𝕜 := ℝ) A
    let Ck : ℕ → ℝ := fun k ↦ N * ‖Tsymm ^ k‖ + ‖BA ^ k‖ ^ 2
    have hCk_bound : ∀ k : ℕ, ‖Tfull ^ k‖ ≤ Ck k := fun k ↦ by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun M ↦ ?_
      let Ms : Matrix n n ℝ := (1 / 2 : ℝ) • (M + Mᵀ)
      let Ma : Matrix n n ℝ := (1 / 2 : ℝ) • (M - Mᵀ)
      have hMs_sym : Ms.IsSymm := by
        rw [Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_transpose,
          add_comm]
      have hMa_skew : Maᵀ = -Ma := by
        rw [Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_transpose, ← smul_neg,
          neg_sub]
      have hM_eq : M = Ms + Ma := by
        ext i j; simp only [Ms, Ma, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
          Matrix.transpose_apply, smul_eq_mul]; ring
      have htr_norm : ‖Mᵀ‖ = ‖M‖ := by
        simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.l2_opNorm_conjTranspose M
      have hMs_norm : ‖Ms‖ ≤ ‖M‖ := by
        calc
          ‖Ms‖ = (1 / 2 : ℝ) * ‖M + Mᵀ‖ := by
              rw [show Ms = (1 / 2 : ℝ) • (M + Mᵀ) from rfl, norm_smul]; norm_num
          _ ≤ (1 / 2 : ℝ) * (‖M‖ + ‖Mᵀ‖) := by gcongr; exact norm_add_le M Mᵀ
          _ = ‖M‖ := by rw [htr_norm]; ring
      have hMa_norm : ‖Ma‖ ≤ ‖M‖ := by
        calc
          ‖Ma‖ = (1 / 2 : ℝ) * ‖M - Mᵀ‖ := by
              rw [show Ma = (1 / 2 : ℝ) • (M - Mᵀ) from rfl, norm_smul]; norm_num
          _ ≤ (1 / 2 : ℝ) * (‖M‖ + ‖Mᵀ‖) := by gcongr; exact norm_sub_le M Mᵀ
          _ = ‖M‖ := by rw [htr_norm]; ring
      let Ss : Matrix.SymmFrobenius n := Matrix.SymmFrobenius.ofIsSymm Ms hMs_sym
      have hsym_norm : ‖(Tfull ^ k) Ms‖ ≤ N * ‖Tsymm ^ k‖ * ‖M‖ := by
        calc
          ‖(Tfull ^ k) Ms‖ = ‖((Tsymm ^ k) Ss).toMatrix‖ := by
              change ‖(Tfull ^ k) Ss.toMatrix‖ = _; rw [← hpow_res k Ss]
          _ ≤ ‖(Tsymm ^ k) Ss‖ := hS_le _
          _ ≤ ‖Tsymm ^ k‖ * ‖Ss‖ := (Tsymm ^ k).le_opNorm Ss
          _ ≤ ‖Tsymm ^ k‖ * (N * ‖Ss.toMatrix‖) :=
              mul_le_mul_of_nonneg_left (hS_ge Ss) (norm_nonneg _)
          _ ≤ ‖Tsymm ^ k‖ * (N * ‖M‖) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hMs_norm hN_pos.le) (norm_nonneg _)
          _ = N * ‖Tsymm ^ k‖ * ‖M‖ := by ring
      have hskew_norm : ‖(Tfull ^ k) Ma‖ ≤ ‖BA ^ k‖ ^ 2 * ‖M‖ := by
        rw [hpow_skew k Ma hMa_skew]
        have hAk_eq : ‖A ^ k‖ = ‖BA ^ k‖ := by
          have hB : BA ^ k = Matrix.toEuclideanCLM (𝕜 := ℝ) (A ^ k) :=
            (map_pow (Matrix.toEuclideanCLM (𝕜 := ℝ)) A k).symm
          rw [hB, Matrix.cstar_norm_def]
        have hAkt_eq : ‖(A ^ k)ᵀ‖ = ‖A ^ k‖ := by
          simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
            Matrix.l2_opNorm_conjTranspose (A ^ k)
        calc
          ‖A ^ k * Ma * (A ^ k)ᵀ‖
              ≤ ‖A ^ k * Ma‖ * ‖(A ^ k)ᵀ‖ := Matrix.l2_opNorm_mul _ _
          _ ≤ (‖A ^ k‖ * ‖Ma‖) * ‖(A ^ k)ᵀ‖ :=
              mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
          _ = ‖BA ^ k‖ ^ 2 * ‖Ma‖ := by rw [hAkt_eq, hAk_eq]; ring
          _ ≤ ‖BA ^ k‖ ^ 2 * ‖M‖ := by gcongr
      calc
        ‖(Tfull ^ k) M‖ = ‖(Tfull ^ k) Ms + (Tfull ^ k) Ma‖ := by
            conv_lhs => rw [hM_eq, map_add]
        _ ≤ ‖(Tfull ^ k) Ms‖ + ‖(Tfull ^ k) Ma‖ := norm_add_le _ _
        _ ≤ N * ‖Tsymm ^ k‖ * ‖M‖ + ‖BA ^ k‖ ^ 2 * ‖M‖ := add_le_add hsym_norm hskew_norm
        _ = Ck k * ‖M‖ := by simp only [Ck]; ring
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    have hε2 : 0 < ε / 2 := half_pos hε
    have hev1 : ∀ᶠ k : ℕ in atTop,
        (2 : ℝ) ^ (k : ℝ)⁻¹ * (N ^ (k : ℝ)⁻¹ * ‖Tsymm ^ k‖ ^ (k : ℝ)⁻¹) <
          gelfandRadius Tsymm + ε / 2 := by
      have h2 : Tendsto (fun k : ℕ ↦ (2 : ℝ) ^ (k : ℝ)⁻¹) atTop (𝓝 1) :=
        ((Real.continuous_const_rpow (by norm_num)).tendsto' 0 1 (Real.rpow_zero 2)).comp
          tendsto_inv_atTop_nhds_zero_nat
      have hN : Tendsto (fun k : ℕ ↦ N ^ (k : ℝ)⁻¹) atTop (𝓝 1) :=
        ((Real.continuous_const_rpow hN_pos.ne').tendsto' 0 1 (Real.rpow_zero N)).comp
          tendsto_inv_atTop_nhds_zero_nat
      have hlim := h2.mul (hN.mul (tendsto_gelfandRadius Tsymm))
      rw [one_mul, one_mul] at hlim
      exact hlim.eventually (gt_mem_nhds (by linarith))
    have hev2 : ∀ᶠ k : ℕ in atTop,
        (2 : ℝ) ^ (k : ℝ)⁻¹ * (‖BA ^ k‖ ^ (k : ℝ)⁻¹) ^ 2 < gelfandRadius Tsymm + ε / 2 := by
      have h2 : Tendsto (fun k : ℕ ↦ (2 : ℝ) ^ (k : ℝ)⁻¹) atTop (𝓝 1) :=
        ((Real.continuous_const_rpow (by norm_num)).tendsto' 0 1 (Real.rpow_zero 2)).comp
          tendsto_inv_atTop_nhds_zero_nat
      have hlim := h2.mul ((tendsto_gelfandRadius BA).pow 2)
      rw [one_mul] at hlim
      exact hlim.eventually (gt_mem_nhds (lt_of_le_of_lt hsymm_dom (by linarith)))
    have hbound : gelfandRadius Tfull ≤ gelfandRadius Tsymm + ε / 2 := by
      refine le_of_tendsto (tendsto_gelfandRadius Tfull) ?_
      filter_upwards [hev1, hev2, eventually_ge_atTop 1] with k hk1 hk2 hk_pos
      have hk_r : (‖Tfull ^ k‖) ^ (k : ℝ)⁻¹ ≤ (Ck k) ^ (k : ℝ)⁻¹ :=
        Real.rpow_le_rpow (norm_nonneg _) (hCk_bound k) (by positivity)
      have hmax : Ck k ≤ 2 * max (N * ‖Tsymm ^ k‖) (‖BA ^ k‖ ^ 2) := by
        dsimp only [Ck]
        linarith [le_max_left (N * ‖Tsymm ^ k‖) (‖BA ^ k‖ ^ 2),
          le_max_right (N * ‖Tsymm ^ k‖) (‖BA ^ k‖ ^ 2)]
      have hmax_r : (Ck k) ^ (k : ℝ)⁻¹ ≤
          (2 * max (N * ‖Tsymm ^ k‖) (‖BA ^ k‖ ^ 2)) ^ (k : ℝ)⁻¹ :=
        Real.rpow_le_rpow (by positivity) hmax (by positivity)
      rw [Real.mul_rpow (by norm_num) (le_max_of_le_left (by positivity))] at hmax_r
      rcases le_total (N * ‖Tsymm ^ k‖) (‖BA ^ k‖ ^ 2) with hm | hm
      · rw [max_eq_right hm,
          show (‖BA ^ k‖ ^ 2) ^ (k : ℝ)⁻¹ = (‖BA ^ k‖ ^ (k : ℝ)⁻¹) ^ 2 by
            rw [← Real.rpow_natCast (‖BA ^ k‖) 2, ← Real.rpow_mul (norm_nonneg _), mul_comm,
              Real.rpow_mul (norm_nonneg _), Real.rpow_natCast]] at hmax_r
        exact (hk_r.trans hmax_r).trans hk2.le
      · rw [max_eq_left hm, Real.mul_rpow hN_pos.le (norm_nonneg _)] at hmax_r
        exact (hk_r.trans hmax_r).trans hk1.le
    exact hbound.trans_lt (by linarith)
  exact le_antisymm hfull_le hsymm_le

end CongruenceAndBlocks

end Papers.arxiv_2606_19179
