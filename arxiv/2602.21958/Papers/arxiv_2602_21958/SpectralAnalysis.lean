module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Pietro Benedusi, Simone Riva, Luca Belluzzi,
and Stefano Serra-Capizzano, "Analysis of eigenvalue clustering leads to optimal scaling in
numerical radiative transfer", arXiv:2602.21958 (v1), https://arxiv.org/abs/2602.21958.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Analysis.Matrix.MatrixSequence.Algebra
public import PaperLib.Analysis.Matrix.MatrixSequence.Clustering
public import Papers.arxiv_2602_21958.ModelAndTransfer
public import Papers.arxiv_2602_21958.Scattering

import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.SingularValues

/-!
# Scattering-Operator Spectral Clustering, Kernel Sampling, and 3D Transfer Preliminaries

This module develops the preliminary spectral-counting and kernel-sampling machinery together with
the asymptotic spectral analysis of the scattering operator `Σ_N = Γ_N Ψ_N W_N` for
`arXiv:2602.21958v1` (Section 4):

1. **Block-diagonal singular-value counting, weighted kernel sampling, and 3D transfer
   (Remark 4.2 `\label{general Omega and k}`, Remark 4.3 `\label{comput}`, Section 3.4
   `\label{sec:3D}`)**:
   exact decomposition of `Matrix.singularValueCountOut 0 ε` across `Matrix.blockDiagonal`,
   weighted quadrature kernel matrices `weightedKernelMatrix` with `‖K_N‖_{S,2} ≤ C_w * M` and
   uniform-rank approximations, Peano–Jordan indicator `a.e.`-continuity for multidimensional
   sampling, and the 3D interpolated long-characteristics operator `multiDimTransfer`.
2. **Scattering operator `Σ_N` for unbounded `γ` (Theorem 4.5)**:
   - `{Ψ_N W_N} ~_σ 0` whenever `N_r → ∞` and `Φ, w` are uniformly bounded.
   - `{Σ_N} ~_σ 0` (weak singular-value clustering at `0`) whenever `{Γ_N}` is sparsely unbounded
     (in particular via multidimensional diagonal sampling of any `a.e.`-continuous, possibly
     unbounded `γ` on a Peano–Jordan set or coordinate box, instantiated on `γ(x) = x₀^{-1/2}`).
3. **Scattering operator `Σ_N` for bounded and symmetrized `γ` (Theorem 4.6 `\label{th:main2}`,
   Remark 4.4 `\label{comput3}`)**:
   - Under bounded `γ, Φ, w`: weak singular-value and eigenvalue clustering at `0` for `N_r → ∞`
     (with arbitrary `N_s`), and strong clustering at `0` when `N_s` is bounded.
   - Under `γ > 0`, `w > 0`, symmetric `Φ`, and sparsely unbounded `{Γ_N}` (Remark 4.4): weak
     eigenvalue clustering `{Σ_N} ~_λ 0` via diagonal similarity to a
     Hermitian matrix.
   - Sharpness / Erratum counterexample (`not_isStrongCluster_sigmaScattering_unbounded_Ns`)
     showing `‖Σ_N‖_{S,2}² = (N + 2) / 4 → ∞` and failure of strong clustering at `0` when
     `N_s, N_r → ∞`.

## Main declarations

- `singularValueCountOut_zero_blockDiagonal`, `weightedKernelMatrix`,
  `schattenNorm_two_weightedKernelMatrix_le`,
  `isStrongSingularValueCluster_weightedKernelMatrix_zero`,
  `isStrongEigenvalueCluster_weightedKernelMatrix_zero`,
  `exists_low_rank_approx_weightedKernelMatrix`,
  `ae_continuousAt_indicator_of_isPeanoJordanMeasurable`, `multiDimTransfer`,
  `schattenNorm_two_sq_multiDimTransfer_le`, `l2_opNorm_multiDimTransfer_le`.
- `isZeroSingularValueDistrib_psi_mul_weight`, `isZeroSingularValueDistrib_sigmaScattering`,
  `hasSingularValueDistrib_sigmaScattering_zero`,
  `isZeroSingularValueDistrib_sigmaScattering_of_diagonal_sampling`,
  `unbounded_invSqrt_sigmaScattering_witness`.
- `isWeakSingularValueCluster_sigmaScattering_of_bounded`,
  `isWeakEigenvalueCluster_sigmaScattering_of_bounded`, `hasDistrib_sigmaScattering_of_bounded`,
  `isStrongSingularValueCluster_sigmaScattering_zero`,
  `isStrongEigenvalueCluster_sigmaScattering_zero`,
  `isWeakEigenvalueCluster_sigmaScattering_of_pos_symm`,
  `not_isStrongCluster_sigmaScattering_unbounded_Ns`.

## Source correspondence

- `main.tex` (`arXiv:2602.21958v1`, Sections 4.1–4.2):
  - Remark 4.2, Remark 4.3:
    `weightedKernelMatrix`, `schattenNorm_two_weightedKernelMatrix_le`,
    `isStrong*_weightedKernelMatrix_zero`, `exists_low_rank_approx_weightedKernelMatrix`,
    `ae_continuousAt_indicator_of_isPeanoJordanMeasurable`.
  - Section 3.4: `multiDimTransfer`, `schattenNorm_two_sq_multiDimTransfer_le`,
    `l2_opNorm_multiDimTransfer_le`.
  - Theorem 4.5: `isZeroSingularValueDistrib_psi_mul_weight`,
    `isZeroSingularValueDistrib_sigmaScattering`, `hasSingularValueDistrib_sigmaScattering_zero`,
    `isZeroSingularValueDistrib_sigmaScattering_of_diagonal_sampling`,
    `unbounded_invSqrt_sigmaScattering_witness`.
  - Theorem 4.6, Remark 4.4:
    `isWeak*_sigmaScattering_of_bounded`, `hasDistrib_sigmaScattering_of_bounded`,
    `isStrong*_sigmaScattering_zero`, `isWeakEigenvalueCluster_sigmaScattering_of_pos_symm`,
    `not_isStrongCluster_sigmaScattering_unbounded_Ns`.

## Formalization Notes

- **Strong clustering claim in Theorem 4.6 (`\label{th:main2}`, `arXiv:2602.21958v1`, lines
  1099–1107)**:
  With bounded `γ`, `Σ_N` satisfies `‖Σ_N‖_{S,2} = O(1)` and strong clustering at `0` when `N_s` is
  uniformly bounded (`isStrongSingularValueCluster_sigmaScattering_zero`,
  `isStrongEigenvalueCluster_sigmaScattering_zero`). Under simultaneous refinement
  (`N_s, N_r → ∞`), `‖Σ_N‖_{S,2}` diverges and strong clustering fails
  (`not_isStrongCluster_sigmaScattering_unbounded_Ns`), while weak clustering in both singular
  values and eigenvalues (`{Σ_N} ~_σ 0`, `{Σ_N} ~_λ 0`) holds whenever `N_r → ∞`
  (`isWeakSingularValueCluster_sigmaScattering_of_bounded`,
  `isWeakEigenvalueCluster_sigmaScattering_of_bounded`).
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory Metric Set Topology
open scoped BigOperators Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2602_21958

/-! ### 1. Singular-Value Counting, Weighted Kernel Sampling, Peano–Jordan Sets, and 3D Transfer -/

section AuxiliaryAndGeneral

private lemma schattenNorm_two_sq_eq_sum_sq_real {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) :
    Matrix.schattenNorm 2 A ^ 2 = ∑ i : n, ∑ j : n, (A i j) ^ 2 := by
  rw [Matrix.schattenNorm_two_sq_eq_re_trace_conjTranspose_mul]
  simp only [RCLike.re_to_real, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, star_trivial]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- If `‖A_N‖_{S,2}² ≤ d_N r_N` eventually with `r_N → 0`, then
`‖A_N‖_{S,2} = o(d_N^{1/2})`. -/
lemma isLittleO_schattenNorm_two_of_sq_le {d : ℕ → ℕ}
    {A : ∀ N, Matrix (Fin (d N)) (Fin (d N)) ℝ} {r : ℕ → ℝ}
    (hr_tend : Tendsto r atTop (𝓝 0))
    (hbound : ∀ᶠ N in atTop, Matrix.schattenNorm 2 (A N) ^ 2 ≤ (d N : ℝ) * r N) :
    (fun N ↦ Matrix.schattenNorm 2 (A N)) =o[atTop] fun N ↦ (d N : ℝ) ^ (1 / 2 : ℝ) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have hsq_ev : ∀ᶠ N in atTop, r N ≤ c ^ 2 :=
    hr_tend.eventually (ge_mem_nhds (sq_pos_of_pos hc))
  filter_upwards [hbound, hsq_ev] with N hAN hrN
  rw [Real.norm_of_nonneg (Matrix.schattenNorm_nonneg 2 _),
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _),
    ← Real.sqrt_eq_rpow]
  have hsq : Matrix.schattenNorm 2 (A N) ^ 2 ≤ (c * Real.sqrt (d N : ℝ)) ^ 2 := by
    calc Matrix.schattenNorm 2 (A N) ^ 2
        ≤ (d N : ℝ) * r N := hAN
      _ ≤ (d N : ℝ) * c ^ 2 := mul_le_mul_of_nonneg_left hrN (Nat.cast_nonneg _)
      _ = (c * Real.sqrt (d N : ℝ)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; ring
  exact (sq_le_sq₀ (Matrix.schattenNorm_nonneg 2 _)
    (mul_nonneg hc.le (Real.sqrt_nonneg _))).mp hsq

private lemma multiset_countP_sum {α ι : Type*} (p : α → Prop) [DecidablePred p]
    (s : Finset ι) (f : ι → Multiset α) :
    (∑ i ∈ s, f i).countP p = ∑ i ∈ s, (f i).countP p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Multiset.countP_add, ih]

/-- Eigenvalue multiset of the Gram matrix `Mᴴ * M` equals the multiset of squared singular
values of `M`. -/
theorem eigenvalueMultiset_conjTranspose_mul_self {𝕜 : Type*} [RCLike 𝕜] [Algebra 𝕜 ℂ]
    [IsScalarTower ℝ 𝕜 ℂ] {n : ℕ} (M : Matrix (Fin n) (Fin n) 𝕜) :
    Matrix.eigenvalueMultiset (Mᴴ * M) =
      Finset.univ.val.map fun i : Fin n ↦ ((M.toEuclideanLin.singularValues i ^ 2 : ℝ) : ℂ) := by
  obtain ⟨U, V, hM⟩ := Matrix.exists_unitary_mul_diagonal_mul_unitary M
  let σ : Fin n → 𝕜 := fun i ↦ ((M.toEuclideanLin.singularValues i : ℝ) : 𝕜)
  have hdiag : (Matrix.diagonal σ)ᴴ * Matrix.diagonal σ =
      Matrix.diagonal fun i : Fin n ↦ ((M.toEuclideanLin.singularValues i ^ 2 : ℝ) : 𝕜) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.mul_diagonal, Matrix.diagonal_conjTranspose, Matrix.diagonal_apply_eq,
        Pi.star_apply, σ, sq]
      rw [RCLike.star_def, RCLike.conj_ofReal, ← RCLike.ofReal_mul]
    · simp [hij]
  have hgram : Mᴴ * M = (V : Matrix (Fin n) (Fin n) 𝕜)ᴴ *
      (Matrix.diagonal fun i : Fin n ↦ ((M.toEuclideanLin.singularValues i ^ 2 : ℝ) : 𝕜)) *
      (V : Matrix (Fin n) (Fin n) 𝕜) := by
    have hUu : (U : Matrix (Fin n) (Fin n) 𝕜)ᴴ * (U : Matrix (Fin n) (Fin n) 𝕜) = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self U
    calc Mᴴ * M
        = ((U : Matrix (Fin n) (Fin n) 𝕜) * Matrix.diagonal σ *
            (V : Matrix (Fin n) (Fin n) 𝕜))ᴴ *
            ((U : Matrix (Fin n) (Fin n) 𝕜) * Matrix.diagonal σ *
              (V : Matrix (Fin n) (Fin n) 𝕜)) := by
            rw [← hM]
      _ = (V : Matrix (Fin n) (Fin n) 𝕜)ᴴ *
            ((Matrix.diagonal σ)ᴴ *
              ((U : Matrix (Fin n) (Fin n) 𝕜)ᴴ * (U : Matrix (Fin n) (Fin n) 𝕜)) *
              Matrix.diagonal σ) *
            (V : Matrix (Fin n) (Fin n) 𝕜) := by
            simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = (V : Matrix (Fin n) (Fin n) 𝕜)ᴴ * ((Matrix.diagonal σ)ᴴ * Matrix.diagonal σ) *
            (V : Matrix (Fin n) (Fin n) 𝕜) := by
            rw [hUu, Matrix.mul_one]
      _ = _ := by rw [hdiag]
  let Vs : Matrix.unitaryGroup (Fin n) 𝕜 := star V
  have hconj : Mᴴ * M = (Vs : Matrix (Fin n) (Fin n) 𝕜) *
      (Matrix.diagonal fun i : Fin n ↦ ((M.toEuclideanLin.singularValues i ^ 2 : ℝ) : 𝕜)) *
      (Vs : Matrix (Fin n) (Fin n) 𝕜)ᴴ := by
    simpa [Vs, Unitary.coe_star, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
      using hgram
  rw [hconj, Matrix.eigenvalueMultiset_unitary_conj, Matrix.eigenvalueMultiset_diagonal]
  refine Multiset.map_congr rfl fun i _ ↦ ?_
  change algebraMap 𝕜 ℂ (algebraMap ℝ 𝕜 _) = _
  rw [← IsScalarTower.algebraMap_apply ℝ 𝕜 ℂ, Complex.coe_algebraMap]

/-- For `ε ≥ 0`, `singularValueCountOut 0 ε M` equals the number of eigenvalues of `Mᴴ * M` with
real part at least `ε ^ 2`. -/
theorem singularValueCountOut_zero_eq_countP_gram {𝕜 : Type*} [RCLike 𝕜] [Algebra 𝕜 ℂ]
    [IsScalarTower ℝ 𝕜 ℂ] {n : ℕ} (M : Matrix (Fin n) (Fin n) 𝕜) {ε : ℝ} (hε : 0 ≤ ε) :
    Matrix.singularValueCountOut 0 ε M =
      (Matrix.eigenvalueMultiset (Mᴴ * M)).countP fun z : ℂ ↦ ε ^ 2 ≤ z.re := by
  classical
  rw [Matrix.singularValueCountOut_zero_eq_gt, eigenvalueMultiset_conjTranspose_mul_self,
    Multiset.countP_map, Finset.card_def, Finset.filter_val]
  congr 2; ext i
  simp only [Complex.ofReal_re]
  exact (sq_le_sq₀ hε (M.toEuclideanLin.singularValues_nonneg i)).symm

/-- Reindexing preserves `singularValueCountOut 0 ε`. -/
theorem singularValueCountOut_zero_reindex {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ}
    (e : Fin m ≃ Fin n) (ε : ℝ) (M : Matrix (Fin m) (Fin m) 𝕜) :
    Matrix.singularValueCountOut 0 ε (Matrix.reindex e e M) =
      Matrix.singularValueCountOut 0 ε M := by
  classical
  have hmn : m = n := by simpa using Fintype.card_congr e
  subst hmn
  rw [Matrix.singularValueCountOut_zero_eq_gt, Matrix.singularValueCountOut_zero_eq_gt,
    Matrix.singularValues_toEuclideanLin_reindex]

/-- Exact additivity of `singularValueCountOut 0 ε` across a reindexed block-diagonal matrix
`Matrix.reindex e e (Matrix.blockDiagonal B)` for any indexing equivalence
`e : Fin S × Fin R ≃ Fin (S * R)`. -/
theorem singularValueCountOut_zero_blockDiagonal_equiv {S R : ℕ}
    (e : Fin S × Fin R ≃ Fin (S * R)) (B : Fin R → Matrix (Fin S) (Fin S) ℝ)
    {ε : ℝ} (hε : 0 ≤ ε) :
    Matrix.singularValueCountOut 0 ε
        (Matrix.reindex e e (Matrix.blockDiagonal B)) =
      ∑ k : Fin R, Matrix.singularValueCountOut 0 ε (B k) := by
  classical
  let M : Matrix (Fin (S * R)) (Fin (S * R)) ℝ :=
    Matrix.reindex e e (Matrix.blockDiagonal B)
  have hgram : Mᴴ * M = Matrix.reindex e e (Matrix.blockDiagonal fun k ↦ (B k)ᴴ * B k) := by
    ext i j
    simp only [M, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.reindex_apply,
      Matrix.submatrix_apply, star_trivial]
    rw [← Equiv.sum_comp e fun x ↦
      Matrix.blockDiagonal B (e.symm x) (e.symm i) *
        Matrix.blockDiagonal B (e.symm x) (e.symm j)]
    simp only [Equiv.symm_apply_apply]
    obtain ⟨si, ri⟩ := e.symm i
    obtain ⟨sj, rj⟩ := e.symm j
    rw [Fintype.sum_prod_type]
    by_cases hr : ri = rj
    · subst hr
      rw [Matrix.blockDiagonal_apply_eq]
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial]
      refine Finset.sum_congr rfl fun sp _ ↦ ?_
      rw [Finset.sum_eq_single ri (fun rp _ hp ↦ by simp [Matrix.blockDiagonal_apply_ne _ _ _ hp])
        (fun h ↦ absurd (Finset.mem_univ ri) h)]
      simp [Matrix.blockDiagonal_apply_eq]
    · rw [Matrix.blockDiagonal_apply_ne _ _ _ hr]
      refine Finset.sum_eq_zero fun sp _ ↦ Finset.sum_eq_zero fun rp _ ↦ ?_
      by_cases h1 : rp = ri
      · subst h1; simp [Matrix.blockDiagonal_apply_ne _ _ _ hr]
      · simp [Matrix.blockDiagonal_apply_ne _ _ _ h1]
  rw [singularValueCountOut_zero_eq_countP_gram M hε, hgram, Matrix.eigenvalueMultiset_reindex,
    Matrix.eigenvalueMultiset_blockDiagonal, multiset_countP_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [singularValueCountOut_zero_eq_countP_gram (B k) hε]

/-- Exact additivity of `singularValueCountOut 0 ε` across a reindexed block-diagonal matrix
`Matrix.reindex finProdFinEquiv finProdFinEquiv (Matrix.blockDiagonal B)`. -/
theorem singularValueCountOut_zero_blockDiagonal {S R : ℕ}
    (B : Fin R → Matrix (Fin S) (Fin S) ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    Matrix.singularValueCountOut 0 ε
        (Matrix.reindex finProdFinEquiv finProdFinEquiv (Matrix.blockDiagonal B)) =
      ∑ k : Fin R, Matrix.singularValueCountOut 0 ε (B k) :=
  singularValueCountOut_zero_blockDiagonal_equiv finProdFinEquiv B hε

/-- If `0 < n` and `ε ≤ ‖M‖`, then `1 ≤ Matrix.singularValueCountOut 0 ε M`. -/
theorem one_le_singularValueCountOut_of_le_l2_opNorm {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (hn : 0 < n) {M : Matrix (Fin n) (Fin n) 𝕜} {ε : ℝ} (hε : ε ≤ ‖M‖) :
    1 ≤ Matrix.singularValueCountOut 0 ε M := by
  classical
  rw [Matrix.singularValueCountOut_zero_eq_gt]
  refine Finset.one_le_card.mpr ⟨⟨0, hn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
  rw [Matrix.l2_opNorm_def, LinearEquiv.trans_apply,
    LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero] at hε
  exact hε

/-- For a Hermitian matrix `H`, `eigenvalueCountOut 0 ε H = singularValueCountOut 0 ε H` for every
`ε ≥ 0`. -/
theorem eigenvalueCountOut_zero_eq_singularValueCountOut_of_isHermitian {𝕜 : Type*} [RCLike 𝕜]
    [Algebra 𝕜 ℂ] [IsScalarTower ℝ 𝕜 ℂ] {n : ℕ} {H : Matrix (Fin n) (Fin n) 𝕜}
    (hH : H.IsHermitian) {ε : ℝ} (hε : 0 ≤ ε) :
    Matrix.eigenvalueCountOut 0 ε H = Matrix.singularValueCountOut 0 ε H := by
  classical
  let Uu : Matrix.unitaryGroup (Fin n) 𝕜 := hH.eigenvectorUnitary
  let d : Fin n → 𝕜 := fun i ↦ ((hH.eigenvalues i : ℝ) : 𝕜)
  have hH_eq : H = (Uu : Matrix (Fin n) (Fin n) 𝕜) * Matrix.diagonal d *
      (Uu : Matrix (Fin n) (Fin n) 𝕜)ᴴ := by
    simpa [Uu, d, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, mul_assoc,
      Function.comp_def] using hH.spectral_theorem
  have hgram : Hᴴ * H = (Uu : Matrix (Fin n) (Fin n) 𝕜) *
      Matrix.diagonal (fun i ↦ ((hH.eigenvalues i ^ 2 : ℝ) : 𝕜)) *
      (Uu : Matrix (Fin n) (Fin n) 𝕜)ᴴ := by
    have hUu : (Uu : Matrix (Fin n) (Fin n) 𝕜)ᴴ * (Uu : Matrix (Fin n) (Fin n) 𝕜) = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self Uu
    have hdiag : (Matrix.diagonal d)ᴴ * Matrix.diagonal d =
        Matrix.diagonal fun i ↦ ((hH.eigenvalues i ^ 2 : ℝ) : 𝕜) := by
      ext i j; by_cases hij : i = j
      · subst hij
        simp only [Matrix.mul_diagonal, Matrix.diagonal_conjTranspose, Matrix.diagonal_apply_eq,
          Pi.star_apply, d, sq]
        rw [RCLike.star_def, RCLike.conj_ofReal, ← RCLike.ofReal_mul]
      · simp [hij]
    calc Hᴴ * H = H * H := by rw [hH.eq]
      _ = ((Uu : Matrix (Fin n) (Fin n) 𝕜) * Matrix.diagonal d *
            (Uu : Matrix (Fin n) (Fin n) 𝕜)ᴴ) *
            ((Uu : Matrix (Fin n) (Fin n) 𝕜) * Matrix.diagonal d *
              (Uu : Matrix (Fin n) (Fin n) 𝕜)ᴴ) := by
          rw [hH_eq]
      _ = (Uu : Matrix (Fin n) (Fin n) 𝕜) * (Matrix.diagonal d *
            ((Uu : Matrix (Fin n) (Fin n) 𝕜)ᴴ * (Uu : Matrix (Fin n) (Fin n) 𝕜)) *
            Matrix.diagonal d) * (Uu : Matrix (Fin n) (Fin n) 𝕜)ᴴ := by
          simp only [Matrix.mul_assoc]
      _ = (Uu : Matrix (Fin n) (Fin n) 𝕜) * ((Matrix.diagonal d)ᴴ * Matrix.diagonal d) *
            (Uu : Matrix (Fin n) (Fin n) 𝕜)ᴴ := by
          have hd_herm : (Matrix.diagonal d)ᴴ = Matrix.diagonal d := by
            ext i j; by_cases hij : i = j
            · subst hij; simp [d, RCLike.star_def, RCLike.conj_ofReal]
            · simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply_ne _ (Ne.symm hij),
                Matrix.diagonal_apply_ne _ hij, star_zero]
          rw [hUu, Matrix.mul_one, hd_herm]
      _ = _ := by rw [hdiag]
  rw [singularValueCountOut_zero_eq_countP_gram H hε, hgram,
    Matrix.eigenvalueMultiset_unitary_conj, Matrix.eigenvalueMultiset_diagonal,
    Matrix.eigenvalueCountOut_def, Matrix.eigenvalueMultiset_isHermitian hH,
    Multiset.countP_map, Multiset.countP_map]
  congr 2; ext i
  have hcast : algebraMap 𝕜 ℂ (algebraMap ℝ 𝕜 (hH.eigenvalues i ^ 2)) =
      ((hH.eigenvalues i ^ 2 : ℝ) : ℂ) := by
    rw [← IsScalarTower.algebraMap_apply ℝ 𝕜 ℂ, Complex.coe_algebraMap]
  simp only [dist_zero_right, Complex.norm_real, Real.norm_eq_abs, not_lt,
    hcast, Complex.ofReal_re]
  rw [← sq_abs (hH.eigenvalues i)]
  exact (sq_le_sq₀ hε (abs_nonneg _)).symm

/-- Weighted quadrature kernel matrix `(weightedKernelMatrix k w) i j = w j * k i j` generalizing
`kernelSamplingMatrix` to general Peano–Jordan and quadrature discretizations. -/
def weightedKernelMatrix {n : ℕ} (k : Fin n → Fin n → ℝ) (w : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ w j * k i j

/-- Definitional expansion of `weightedKernelMatrix`. -/
theorem weightedKernelMatrix_def {n : ℕ} (k : Fin n → Fin n → ℝ) (w : Fin n → ℝ) :
    weightedKernelMatrix k w = Matrix.of fun i j ↦ w j * k i j := rfl

/-- Entry formula for `weightedKernelMatrix`. -/
@[simp, grind =]
theorem weightedKernelMatrix_apply {n : ℕ} (k : Fin n → Fin n → ℝ) (w : Fin n → ℝ)
    (i j : Fin n) :
    weightedKernelMatrix k w i j = w j * k i j := rfl

/-- Hilbert–Schmidt (`schattenNorm 2`) bound for `weightedKernelMatrix k w`: whenever
`|k i j| ≤ M` and `|w j| ≤ C_w / n`, `‖weightedKernelMatrix k w‖_{S,2} ≤ C_w * M`. -/
theorem schattenNorm_two_weightedKernelMatrix_le {n : ℕ} (k : Fin n → Fin n → ℝ)
    (w : Fin n → ℝ) {M C_w : ℝ} (hM : 0 ≤ M) (hCw : 0 ≤ C_w)
    (hk : ∀ i j, |k i j| ≤ M) (hw : ∀ j, |w j| ≤ C_w / (n : ℝ)) :
    Matrix.schattenNorm 2 (weightedKernelMatrix k w) ≤ C_w * M := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Subsingleton.elim (weightedKernelMatrix k w) 0, Matrix.schattenNorm_zero two_pos]
    exact mul_nonneg hCw hM
  · have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    refine (sq_le_sq₀ (Matrix.schattenNorm_nonneg 2 _) (mul_nonneg hCw hM)).mp ?_
    rw [schattenNorm_two_sq_eq_sum_sq_real]
    have hentry (i j : Fin n) :
        (weightedKernelMatrix k w i j) ^ 2 ≤ (C_w * M) ^ 2 / (n : ℝ) ^ 2 := by
      rw [weightedKernelMatrix_apply, ← sq_abs]
      have habs : |w j * k i j| ≤ C_w * M / (n : ℝ) := by
        rw [abs_mul]
        exact (mul_le_mul (hw j) (hk i j) (abs_nonneg _) (by positivity)).trans_eq (by ring)
      exact (pow_le_pow_left₀ (abs_nonneg _) habs 2).trans_eq (div_pow _ _ 2)
    calc ∑ i : Fin n, ∑ j : Fin n, (weightedKernelMatrix k w i j) ^ 2
        ≤ ∑ _i : Fin n, ∑ _j : Fin n, (C_w * M) ^ 2 / (n : ℝ) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hentry i j
      _ = (n : ℝ) * ((n : ℝ) * ((C_w * M) ^ 2 / (n : ℝ) ^ 2)) := by simp
      _ = (C_w * M) ^ 2 := by field_simp [hnR.ne']

/-- Strong singular-value clustering at `0` for `weightedKernelMatrix` under uniform kernel and
quadrature weight bounds. -/
theorem isStrongSingularValueCluster_weightedKernelMatrix_zero {d : ℕ → ℕ}
    {k : ∀ N, Fin (d N) → Fin (d N) → ℝ} {w : ∀ N, Fin (d N) → ℝ}
    {M C_w : ℝ} (hM : 0 ≤ M) (hCw : 0 ≤ C_w)
    (hk : ∀ N i j, |k N i j| ≤ M) (hw : ∀ N j, |w N j| ≤ C_w / (d N : ℝ)) :
    Matrix.IsStrongSingularValueCluster d (fun N ↦ weightedKernelMatrix (k N) (w N)) 0 :=
  Matrix.isStrongSingularValueCluster_zero_of_schattenNorm_le two_pos
    (Eventually.of_forall fun N ↦ schattenNorm_two_weightedKernelMatrix_le (k N) (w N) hM hCw
      (hk N) (hw N))

/-- Strong eigenvalue clustering at `0` for `weightedKernelMatrix` under uniform kernel and
quadrature weight bounds. -/
theorem isStrongEigenvalueCluster_weightedKernelMatrix_zero {d : ℕ → ℕ}
    {k : ∀ N, Fin (d N) → Fin (d N) → ℝ} {w : ∀ N, Fin (d N) → ℝ}
    {M C_w : ℝ} (hM : 0 ≤ M) (hCw : 0 ≤ C_w)
    (hk : ∀ N i j, |k N i j| ≤ M) (hw : ∀ N j, |w N j| ≤ C_w / (d N : ℝ)) :
    Matrix.IsStrongEigenvalueCluster d (fun N ↦ weightedKernelMatrix (k N) (w N)) 0 :=
  Matrix.isStrongEigenvalueCluster_zero_of_schattenNorm_le two_pos
    (Eventually.of_forall fun N ↦ schattenNorm_two_weightedKernelMatrix_le (k N) (w N) hM hCw
      (hk N) (hw N))

/-- Low-rank approximation for `weightedKernelMatrix`: for every `ε > 0`, there exists a uniform
rank bound `r` and matrices `R_N` of rank `≤ r` with `‖K_N - R_N‖ ≤ ε`. -/
theorem exists_low_rank_approx_weightedKernelMatrix {d : ℕ → ℕ}
    {k : ∀ N, Fin (d N) → Fin (d N) → ℝ} {w : ∀ N, Fin (d N) → ℝ}
    {M C_w : ℝ} (hM : 0 ≤ M) (hCw : 0 ≤ C_w)
    (hk : ∀ N i j, |k N i j| ≤ M) (hw : ∀ N j, |w N j| ≤ C_w / (d N : ℝ)) :
    ∀ ε : ℝ, 0 < ε → ∃ r : ℕ, ∀ N,
      ∃ R : Matrix (Fin (d N)) (Fin (d N)) ℝ,
        R.rank ≤ r ∧ ‖weightedKernelMatrix (k N) (w N) - R‖ ≤ ε :=
  Matrix.exists_low_rank_approx_of_isStrongSingularValueCluster_zero
    (isStrongSingularValueCluster_weightedKernelMatrix_zero hM hCw hk hw)

/-- If `K` is Peano–Jordan measurable (`volume (frontier K) = 0`) and `γ` is
`volume.restrict K`-a.e. continuous, then extending `γ` by `0` outside `K` yields a
`volume.restrict B`-a.e. continuous function `K.indicator γ`. -/
theorem ae_continuousAt_indicator_of_isPeanoJordanMeasurable {m : ℕ}
    {K B : Set (Fin m → ℝ)} (hK : MeasureTheory.IsPeanoJordanMeasurable K)
    {γ : (Fin m → ℝ) → ℝ} (hγ : ∀ᵐ x ∂(volume.restrict K), ContinuousAt γ x) :
    ∀ᵐ x ∂(volume.restrict B), ContinuousAt (K.indicator γ) x := by
  have hK_null : NullMeasurableSet K volume := by
    rw [show K = interior K ∪ (K \ interior K) from (Set.union_sdiff_cancel interior_subset).symm]
    exact isOpen_interior.nullMeasurableSet.union
      (NullMeasurableSet.of_null (measure_mono_null
        (Set.sdiff_subset_sdiff_left subset_closure) hK.2))
  have hnull_d : volume ({x | ¬ ContinuousAt γ x} ∩ K) = 0 := by
    rw [← Measure.restrict_apply₀' hK_null]; exact ae_iff.mp hγ
  have hsub : {x | ¬ ContinuousAt (K.indicator γ) x} ⊆
      frontier K ∪ ({x | ¬ ContinuousAt γ x} ∩ K) := by
    intro x hx
    by_cases hxf : x ∈ frontier K
    · exact Or.inl hxf
    · refine Or.inr ⟨fun hcont ↦ hx ?_, ?_⟩
      · by_cases hxK : x ∈ K
        · have hx_int : x ∈ interior K := by
            by_contra hnot; exact hxf ⟨subset_closure hxK, hnot⟩
          have heq : K.indicator γ =ᶠ[𝓝 x] γ :=
            Filter.eventuallyEq_of_mem (isOpen_interior.mem_nhds hx_int) fun y hy ↦
              Set.indicator_of_mem (interior_subset hy) γ
          exact (continuousAt_congr heq).mpr hcont
        · have hx_ext : x ∈ (closure K)ᶜ := by
            intro hcl; exact hxf ⟨hcl, fun hint ↦ hxK (interior_subset hint)⟩
          have heq : K.indicator γ =ᶠ[𝓝 x] (fun _ ↦ 0) :=
            Filter.eventuallyEq_of_mem (isClosed_closure.isOpen_compl.mem_nhds hx_ext)
              fun y hy ↦ Set.indicator_of_notMem (fun hyK ↦ hy (subset_closure hyK)) γ
          exact (continuousAt_congr heq).mpr continuousAt_const
      · by_contra hxK
        have hx_ext : x ∈ (closure K)ᶜ := fun hcl ↦ hxf ⟨hcl, fun hint ↦ hxK (interior_subset hint)⟩
        have heq : K.indicator γ =ᶠ[𝓝 x] (fun _ ↦ 0) :=
          Filter.eventuallyEq_of_mem (isClosed_closure.isOpen_compl.mem_nhds hx_ext)
            fun y hy ↦ Set.indicator_of_notMem (fun hyK ↦ hy (subset_closure hyK)) γ
        exact hx ((continuousAt_congr heq).mpr continuousAt_const)
  have hnull_tot : volume {x | ¬ ContinuousAt (K.indicator γ) x} = 0 :=
    measure_mono_null hsub (measure_union_null hK.2 hnull_d)
  exact ae_restrict_of_ae (ae_iff.mpr hnull_tot)

/-- Multi-dimensional space-ordered long-characteristics global transfer matrix
`Λ_N = Pᵀ blockDiag_k (T_{RC,k} Λ_{R,k} T_{CR,k}) P`. -/
def multiDimTransfer {N_s N_r : ℕ} {ι : Fin N_r → Type*} [∀ k, Fintype (ι k)]
    (T_RC : ∀ k, Matrix (Fin N_s) (ι k) ℝ)
    (Λ_R : ∀ k, Matrix (ι k) (ι k) ℝ)
    (T_CR : ∀ k, Matrix (ι k) (Fin N_s) ℝ) :
    Matrix (Fin (N_s * N_r)) (Fin (N_s * N_r)) ℝ :=
  lambdaTransfer fun k ↦ multiDimRayBlock (T_RC k) (Λ_R k) (T_CR k)

/-- Definitional expansion of `multiDimTransfer`. -/
theorem multiDimTransfer_def {N_s N_r : ℕ} {ι : Fin N_r → Type*} [∀ k, Fintype (ι k)]
    (T_RC : ∀ k, Matrix (Fin N_s) (ι k) ℝ)
    (Λ_R : ∀ k, Matrix (ι k) (ι k) ℝ)
    (T_CR : ∀ k, Matrix (ι k) (Fin N_s) ℝ) :
    multiDimTransfer T_RC Λ_R T_CR =
      lambdaTransfer fun k ↦ multiDimRayBlock (T_RC k) (Λ_R k) (T_CR k) := rfl

/-- Explicit entry formula for `multiDimTransfer` in space-major coordinates. -/
@[simp, grind =]
theorem multiDimTransfer_apply {N_s N_r : ℕ} {ι : Fin N_r → Type*} [∀ k, Fintype (ι k)]
    (T_RC : ∀ k, Matrix (Fin N_s) (ι k) ℝ)
    (Λ_R : ∀ k, Matrix (ι k) (ι k) ℝ)
    (T_CR : ∀ k, Matrix (ι k) (Fin N_s) ℝ) (i j : Fin N_s) (k k' : Fin N_r) :
    multiDimTransfer T_RC Λ_R T_CR (finProdFinEquiv (i, k)) (finProdFinEquiv (j, k')) =
      if k = k' then multiDimRayBlock (T_RC k) (Λ_R k) (T_CR k) i j else 0 := by
  rw [multiDimTransfer_def, lambdaTransfer_finProdFinEquiv]

/-- Squared Schatten `2`-norm bound for `multiDimTransfer` under uniform operator-norm bounds on
the interpolation matrices `T_{RC,k}` and `T_{CR,k}` (e.g., from Schur's test). -/
theorem schattenNorm_two_sq_multiDimTransfer_le {N_s N_r : ℕ} {ι : Fin N_r → Type*}
    [∀ k, Fintype (ι k)] [∀ k, DecidableEq (ι k)]
    (T_RC : ∀ k, Matrix (Fin N_s) (ι k) ℝ) (Λ_R : ∀ k, Matrix (ι k) (ι k) ℝ)
    (T_CR : ∀ k, Matrix (ι k) (Fin N_s) ℝ) {C_RC C_CR : ℝ}
    (hTRC : ∀ k, ‖T_RC k‖ ≤ C_RC) (hTCR : ∀ k, ‖T_CR k‖ ≤ C_CR) :
    Matrix.schattenNorm 2 (multiDimTransfer T_RC Λ_R T_CR) ^ 2 ≤
      (C_RC * C_CR) ^ 2 * ∑ k : Fin N_r, Matrix.schattenNorm 2 (Λ_R k) ^ 2 := by
  rw [multiDimTransfer_def, schattenNorm_two_sq_lambdaTransfer, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have h1 := schattenNorm_two_multiDimRayBlock_le (T_RC k) (Λ_R k) (T_CR k)
  have hRC_k : 0 ≤ C_RC := (norm_nonneg _).trans (hTRC k)
  have h2 : Matrix.schattenNorm 2 (multiDimRayBlock (T_RC k) (Λ_R k) (T_CR k)) ≤
      (C_RC * C_CR) * Matrix.schattenNorm 2 (Λ_R k) := by
    calc Matrix.schattenNorm 2 (multiDimRayBlock (T_RC k) (Λ_R k) (T_CR k))
        ≤ ‖T_RC k‖ * Matrix.schattenNorm 2 (Λ_R k) * ‖T_CR k‖ := h1
      _ ≤ C_RC * Matrix.schattenNorm 2 (Λ_R k) * C_CR :=
          mul_le_mul (mul_le_mul_of_nonneg_right (hTRC k) (Matrix.schattenNorm_nonneg 2 _))
            (hTCR k) (norm_nonneg _) (mul_nonneg hRC_k (Matrix.schattenNorm_nonneg 2 _))
      _ = (C_RC * C_CR) * Matrix.schattenNorm 2 (Λ_R k) := by ring
  simpa [mul_pow] using pow_le_pow_left₀ (Matrix.schattenNorm_nonneg 2 _) h2 2

/-- Uniform `ℓ²` operator-norm bound for `multiDimTransfer`. -/
theorem l2_opNorm_multiDimTransfer_le {N_s N_r : ℕ} {ι : Fin N_r → Type*}
    [∀ k, Fintype (ι k)] [∀ k, DecidableEq (ι k)]
    (T_RC : ∀ k, Matrix (Fin N_s) (ι k) ℝ) (Λ_R : ∀ k, Matrix (ι k) (ι k) ℝ)
    (T_CR : ∀ k, Matrix (ι k) (Fin N_s) ℝ) {C_RC C_L C_CR : ℝ}
    (hRC : 0 ≤ C_RC) (hL : 0 ≤ C_L) (hCR : 0 ≤ C_CR)
    (hTRC : ∀ k, ‖T_RC k‖ ≤ C_RC) (hΛ : ∀ k, ‖Λ_R k‖ ≤ C_L) (hTCR : ∀ k, ‖T_CR k‖ ≤ C_CR) :
    ‖multiDimTransfer T_RC Λ_R T_CR‖ ≤ C_RC * C_L * C_CR := by
  rw [multiDimTransfer_def]
  refine l2_opNorm_lambdaTransfer_le _ (mul_nonneg (mul_nonneg hRC hL) hCR) fun k ↦ ?_
  calc ‖multiDimRayBlock (T_RC k) (Λ_R k) (T_CR k)‖
      ≤ ‖T_RC k‖ * ‖Λ_R k‖ * ‖T_CR k‖ := l2_opNorm_multiDimRayBlock_le _ _ _
    _ ≤ C_RC * C_L * C_CR :=
        mul_le_mul (mul_le_mul (hTRC k) (hΛ k) (norm_nonneg _) hRC) (hTCR k)
          (norm_nonneg _) (mul_nonneg hRC hL)

end AuxiliaryAndGeneral

/-! ### 2. Theorem 4.5: Weak Zero-Clustering of `Σ_N` for Unbounded `γ` -/

section Main1

/-- If `N_r N → ∞` and `Φ`, `w` are uniformly bounded, then the quadrature-kernel factor
`{Ψ_N W_N}` is zero-distributed in singular values (`{Ψ_N W_N} ~_σ 0`). -/
theorem isZeroSingularValueDistrib_psi_mul_weight {N_s N_r : ℕ → ℕ}
    (hd : Tendsto (fun N ↦ N_s N * N_r N) atTop atTop) (hNr : Tendsto N_r atTop atTop)
    {Φ : ∀ N, Fin (N_s N) → Fin (N_r N) → Fin (N_r N) → ℝ}
    {w : ∀ N, Fin (N_r N) → ℝ} {M_Φ M_w : ℝ} (hM_Φ : 0 ≤ M_Φ) (hM_w : 0 ≤ M_w)
    (hΦ : ∀ N i k k', |Φ N i k k'| ≤ M_Φ) (hw : ∀ N k, |w N k| ≤ M_w) :
    Matrix.IsZeroSingularValueDistrib (fun N ↦ N_s N * N_r N)
      (fun N ↦ psiMatrix (Φ N) * weightMatrix (N_s N) (w N)) := by
  rw [Matrix.isZeroSingularValueDistrib_iff_isWeakSingularValueCluster_zero hd]
  refine Matrix.isWeakSingularValueCluster_zero_of_schattenNorm_littleO two_pos ?_
  have hrate : Tendsto (fun N ↦ (M_Φ * M_w) ^ 2 / (N_r N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hNr)
  refine isLittleO_schattenNorm_two_of_sq_le hrate ?_
  filter_upwards [hNr.eventually_gt_atTop 0] with N hNr_pos
  have hNr_ne : (N_r N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hNr_pos).ne'
  calc Matrix.schattenNorm 2 (psiMatrix (Φ N) * weightMatrix (N_s N) (w N)) ^ 2
      ≤ (N_s N : ℝ) * (M_Φ * M_w) ^ 2 :=
        schattenNorm_two_sq_psi_mul_weight_le hM_Φ hM_w (hΦ N) (hw N)
    _ = ((N_s N * N_r N : ℕ) : ℝ) * ((M_Φ * M_w) ^ 2 / (N_r N : ℝ)) := by
        rw [Nat.cast_mul]; field_simp [hNr_ne]

/-- **Zero singular-value distribution of `sigmaScattering` (operator-algebra form)**: whenever
`{Γ_N}` is sparsely unbounded, `N_r N → ∞`, and `Φ, w` are uniformly bounded, the scattering
sequence `Σ_N = Γ_N Ψ_N W_N` is zero-distributed (`{Σ_N} ~_σ 0`) and weakly clustered at `0` in
singular values. -/
theorem isZeroSingularValueDistrib_sigmaScattering {N_s N_r : ℕ → ℕ}
    (hd : Tendsto (fun N ↦ N_s N * N_r N) atTop atTop) (hNr : Tendsto N_r atTop atTop)
    {γ : ∀ N, Fin (N_s N) → Fin (N_r N) → ℝ}
    {Φ : ∀ N, Fin (N_s N) → Fin (N_r N) → Fin (N_r N) → ℝ}
    {w : ∀ N, Fin (N_r N) → ℝ} {M_Φ M_w : ℝ} (hM_Φ : 0 ≤ M_Φ) (hM_w : 0 ≤ M_w)
    (hγ_su : Matrix.IsSparselyUnbounded (fun N ↦ N_s N * N_r N) (fun N ↦ gammaMatrix (γ N)))
    (hΦ : ∀ N i k k', |Φ N i k k'| ≤ M_Φ) (hw : ∀ N k, |w N k| ≤ M_w) :
    Matrix.IsZeroSingularValueDistrib (fun N ↦ N_s N * N_r N)
      (fun N ↦ sigmaScattering (γ N) (Φ N) (w N)) := by
  have hpsi := isZeroSingularValueDistrib_psi_mul_weight hd hNr hM_Φ hM_w hΦ hw
  simpa only [sigmaScattering_eq_gammaMatrix_mul] using
    hpsi.mul_left_of_isSparselyUnbounded hγ_su

/-- Measure-space `HasSingularValueDistrib` form of zero singular-value clustering for
`sigmaScattering`: `{Σ_N} ~_σ (0, K)` on any positive finite measure space `(μ, K)` when `{Γ_N}` is
sparsely unbounded, `N_r N → ∞`, and `Φ, w` are uniformly bounded. -/
theorem hasSingularValueDistrib_sigmaScattering_zero {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {K : Set Ω} (hK_pos : 0 < μ K) (hK_top : μ K < ⊤)
    {N_s N_r : ℕ → ℕ} (hd : Tendsto (fun N ↦ N_s N * N_r N) atTop atTop)
    (hNr : Tendsto N_r atTop atTop)
    {γ : ∀ N, Fin (N_s N) → Fin (N_r N) → ℝ}
    {Φ : ∀ N, Fin (N_s N) → Fin (N_r N) → Fin (N_r N) → ℝ}
    {w : ∀ N, Fin (N_r N) → ℝ} {M_Φ M_w : ℝ} (hM_Φ : 0 ≤ M_Φ) (hM_w : 0 ≤ M_w)
    (hγ_su : Matrix.IsSparselyUnbounded (fun N ↦ N_s N * N_r N) (fun N ↦ gammaMatrix (γ N)))
    (hΦ : ∀ N i k k', |Φ N i k k'| ≤ M_Φ) (hw : ∀ N k, |w N k| ≤ M_w) :
    Matrix.HasSingularValueDistrib μ K (fun N ↦ N_s N * N_r N)
      (fun N ↦ sigmaScattering (γ N) (Φ N) (w N)) (fun _ ↦ 0) := by
  have hzero := isZeroSingularValueDistrib_sigmaScattering hd hNr hM_Φ hM_w hγ_su hΦ hw
  have hweak := (Matrix.isZeroSingularValueDistrib_iff_isWeakSingularValueCluster_zero hd _).mp
    hzero
  exact (Matrix.hasSingularValueDistrib_const_iff_isWeakSingularValueCluster
    hK_pos hK_top hd _ le_rfl).mpr (by simpa using hweak)

/-- **Zero singular-value distribution of `sigmaScattering` under multidimensional diagonal
sampling**: when `Γ_N` samples a (possibly unbounded) `a.e.`-continuous coefficient `γ_fn` on a
coordinate box `B = ∏ [a_j, b_j]` (in particular `K.indicator γ_fn` for a Peano–Jordan set `K ⊆ B`
via `ae_continuousAt_indicator_of_isPeanoJordanMeasurable`), `N_r N → ∞`, and `Φ, w` are uniformly
bounded, `{Σ_N} ~_σ 0`. -/
theorem isZeroSingularValueDistrib_sigmaScattering_of_diagonal_sampling
    {m : ℕ} {a b : Fin m → ℝ} (hab : ∀ j, a j < b j)
    {grid : ℕ → Fin m → ℕ} (hgrid : ∀ j, Tendsto (fun n ↦ grid n j) atTop atTop)
    {sample : ∀ n, (∀ j, Fin (grid n j)) → (Fin m → ℝ)}
    (hsample : ∀ n idx j, sample n idx j ∈ Set.Icc
      (a j + (idx j : ℝ) / (grid n j : ℝ) * (b j - a j))
      (a j + ((idx j : ℝ) + 1) / (grid n j : ℝ) * (b j - a j)))
    {N_s N_r : ℕ → ℕ} (hd : Tendsto (fun N ↦ N_s N * N_r N) atTop atTop)
    (hNr : Tendsto N_r atTop atTop)
    (e : ∀ N, Fin (N_s N * N_r N) ≃ (∀ j, Fin (grid N j)))
    {γ_fn : (Fin m → ℝ) → ℝ}
    (hγ : ∀ᵐ x ∂(volume.restrict (Set.pi Set.univ fun j ↦ Set.Icc (a j) (b j))),
      ContinuousAt γ_fn x)
    {Φ : ∀ N, Fin (N_s N) → Fin (N_r N) → Fin (N_r N) → ℝ}
    {w : ∀ N, Fin (N_r N) → ℝ} {M_Φ M_w : ℝ} (hM_Φ : 0 ≤ M_Φ) (hM_w : 0 ≤ M_w)
    (hΦ : ∀ N i k k', |Φ N i k k'| ≤ M_Φ) (hw : ∀ N k, |w N k| ≤ M_w) :
    Matrix.IsZeroSingularValueDistrib (fun N ↦ N_s N * N_r N)
      (fun N ↦ sigmaScattering
        (fun i k ↦ γ_fn (sample N (e N (finProdFinEquiv (i, k))))) (Φ N) (w N)) := by
  have hdist := Matrix.hasSingularValueDistrib_diagonal_sampling hab hgrid hsample e hγ
  have hsu := hdist.isSparselyUnbounded
  have heq : (fun N ↦ Matrix.diagonal fun i : Fin (N_s N * N_r N) ↦
      γ_fn (sample N (e N i))) =
      (fun N ↦ gammaMatrix fun i k ↦ γ_fn (sample N (e N (finProdFinEquiv (i, k))))) := by
    funext N; ext p q
    rw [gammaMatrix_def]
    simp only [Matrix.diagonal_apply]
    by_cases hpq : p = q
    · subst hpq
      simp only [↓reduceIte, finProdFinEquiv_symm_apply]
      congr 2
      exact congrArg (e N) (finProdFinEquiv.apply_symm_apply p).symm
    · simp [hpq]
  rw [heq] at hsu
  exact isZeroSingularValueDistrib_sigmaScattering hd hNr hM_Φ hM_w hsu hΦ hw

/-- Concrete non-vacuity witness with an **unbounded** improper Riemann-integrable coefficient
`γ(x, r) = x₀^{-1/2}` on `(0, 1] × [0, 1]` (`0` at `x₀ = 0`): `{Σ_N} ~_σ 0` holds via
`isZeroSingularValueDistrib_sigmaScattering_of_diagonal_sampling`. -/
theorem unbounded_invSqrt_sigmaScattering_witness :
    let γ_fn : (Fin 2 → ℝ) → ℝ := fun x ↦ if 0 < x 0 then (x 0) ^ (-(1 / 2 : ℝ)) else 0
    Matrix.IsZeroSingularValueDistrib (fun N ↦ (N + 1) * (N + 1))
      (fun N ↦ sigmaScattering
        (fun i k ↦ γ_fn ![((i : ℝ) + 1 / 2) / ((N : ℝ) + 1),
          ((k : ℝ) + 1 / 2) / ((N : ℝ) + 1)])
        (fun _ _ _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ))) := by
  intro γ_fn
  let a : Fin 2 → ℝ := fun _ ↦ 0
  let b : Fin 2 → ℝ := fun _ ↦ 1
  have hab : ∀ j, a j < b j := fun _ ↦ zero_lt_one
  let grid : ℕ → Fin 2 → ℕ := fun N _ ↦ N + 1
  have hgrid : ∀ j, Tendsto (fun n ↦ grid n j) atTop atTop :=
    fun _ ↦ tendsto_add_atTop_nat 1
  let sample : ∀ N, (∀ j : Fin 2, Fin (grid N j)) → (Fin 2 → ℝ) :=
    fun N idx ↦ ![((idx 0 : ℝ) + 1 / 2) / ((N : ℝ) + 1), ((idx 1 : ℝ) + 1 / 2) / ((N : ℝ) + 1)]
  have hsample : ∀ N idx (j : Fin 2), sample N idx j ∈ Set.Icc
      (a j + (idx j : ℝ) / (grid N j : ℝ) * (b j - a j))
      (a j + ((idx j : ℝ) + 1) / (grid N j : ℝ) * (b j - a j)) := by
    intro N idx j
    have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    rcases j with ⟨j, hj⟩
    match j with
    | 0 =>
      change _ ∈ Set.Icc (a 0 + (idx 0 : ℝ) / (grid N 0 : ℝ) * (b 0 - a 0))
        (a 0 + ((idx 0 : ℝ) + 1) / (grid N 0 : ℝ) * (b 0 - a 0))
      simp only [a, b, grid, sample, sub_zero, mul_one, zero_add, Set.mem_Icc,
        Nat.cast_add, Nat.cast_one]
      constructor <;> apply div_le_div_of_nonneg_right _ hN.le <;> linarith
    | 1 =>
      change _ ∈ Set.Icc (a 1 + (idx 1 : ℝ) / (grid N 1 : ℝ) * (b 1 - a 1))
        (a 1 + ((idx 1 : ℝ) + 1) / (grid N 1 : ℝ) * (b 1 - a 1))
      simp only [a, b, grid, sample, sub_zero, mul_one, zero_add, Set.mem_Icc,
        Nat.cast_add, Nat.cast_one]
      constructor <;> apply div_le_div_of_nonneg_right _ hN.le <;> linarith
  let e : ∀ N, Fin ((N + 1) * (N + 1)) ≃ (∀ j : Fin 2, Fin (grid N j)) := fun N ↦
    finProdFinEquiv.symm.trans
      { toFun := fun ik j ↦ match j with | 0 => ik.1 | 1 => ik.2
        invFun := fun f ↦ (f 0, f 1)
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun f ↦ funext fun j ↦ by fin_cases j <;> rfl }
  have hγ : ∀ᵐ x ∂(volume.restrict (Set.pi Set.univ fun j : Fin 2 ↦ Set.Icc (a j) (b j))),
      ContinuousAt γ_fn x := by
    rw [ae_restrict_iff' (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)]
    have hnull0 : volume {x : Fin 2 → ℝ | x 0 = 0} = 0 := by
      have heq : {x : Fin 2 → ℝ | x 0 = 0} =
          Set.pi Set.univ fun j : Fin 2 ↦ if j = 0 then ({0} : Set ℝ) else Set.univ := by
        ext x; simp only [Set.mem_ofPred_eq, Set.mem_univ_pi]
        exact ⟨fun h j ↦ by fin_cases j <;> simp [h], fun h ↦ by simpa using h 0⟩
      rw [heq, volume_pi_pi]; exact Finset.prod_eq_zero (Finset.mem_univ 0) (by simp)
    have hle : volume {x : Fin 2 → ℝ | x ∈ Set.pi Set.univ (fun j ↦ Set.Icc (a j) (b j)) ∧
        ¬ ContinuousAt γ_fn x} = 0 := by
      refine measure_mono_null (fun x ⟨hxB, hnc⟩ ↦ ?_) hnull0
      show x ∈ {x : Fin 2 → ℝ | x 0 = 0}
      by_contra hx0
      have hpos : 0 < x 0 := lt_of_le_of_ne (hxB 0 (Set.mem_univ 0)).1 (Ne.symm hx0)
      have hev : γ_fn =ᶠ[𝓝 x] fun y ↦ (y 0) ^ (-(1 / 2 : ℝ)) :=
        Filter.eventuallyEq_of_mem ((isOpen_lt continuous_const (continuous_apply 0)).mem_nhds hpos)
          fun y hy ↦ by change 0 < y 0 at hy; dsimp [γ_fn]; simp [hy]
      exact hnc ((continuousAt_congr hev).mpr (ContinuousAt.rpow ((continuous_apply 0).continuousAt)
        continuousAt_const (Or.inl hpos.ne')))
    rw [ae_iff]
    refine measure_mono_null (fun x hx ↦ ?_) hle
    simp only [Set.mem_ofPred_eq, not_imp] at hx ⊢
    exact hx
  have hd : Tendsto (fun N ↦ (N + 1) * (N + 1)) atTop atTop :=
    (tendsto_add_atTop_nat 1).atTop_mul_atTop₀ (tendsto_add_atTop_nat 1)
  have hNr : Tendsto (fun N ↦ N + 1) atTop atTop := tendsto_add_atTop_nat 1
  have hmain : Matrix.IsZeroSingularValueDistrib (fun N ↦ (N + 1) * (N + 1))
      (fun N ↦ sigmaScattering
        (fun i k ↦ γ_fn (sample N (e N (finProdFinEquiv (i, k)))))
        (fun _ _ _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ))) :=
    isZeroSingularValueDistrib_sigmaScattering_of_diagonal_sampling
      hab hgrid hsample hd hNr e hγ (M_Φ := 1) (M_w := 1) zero_le_one zero_le_one
      (Φ := fun _ _ _ _ ↦ (1 : ℝ)) (w := fun _ _ ↦ (1 : ℝ))
      (fun _ _ _ _ ↦ by norm_num) (fun _ _ ↦ by norm_num)
  have hfun : (fun N : ℕ ↦ sigmaScattering
      (fun i k ↦ γ_fn (sample N (e N (finProdFinEquiv (i, k)))))
      (fun _ _ _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ))) =
      (fun N : ℕ ↦ sigmaScattering
        (fun i k ↦ γ_fn ![((i : ℝ) + 1 / 2) / ((N : ℝ) + 1),
          ((k : ℝ) + 1 / 2) / ((N : ℝ) + 1)])
        (fun _ _ _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ))) := by
    funext N; ext p q
    obtain ⟨⟨i, k⟩, rfl⟩ := finProdFinEquiv.surjective p
    obtain ⟨⟨j, k'⟩, rfl⟩ := finProdFinEquiv.surjective q
    simp only [sigmaScattering_apply]
    congr 2; simp [sample, e]
  exact hfun ▸ hmain

end Main1

/-! ### 3. Theorem 4.6 and Remark 4.4 -/

section Main2

/-- Weak singular-value clustering at `0` (`{Σ_N} ~_σ 0`) under bounded `γ, Φ, w` and `N_r → ∞`
(with arbitrary `N_s`). -/
theorem isWeakSingularValueCluster_sigmaScattering_of_bounded {N_s N_r : ℕ → ℕ}
    (hNr : Tendsto N_r atTop atTop)
    {γ : ∀ N, Fin (N_s N) → Fin (N_r N) → ℝ}
    {Φ : ∀ N, Fin (N_s N) → Fin (N_r N) → Fin (N_r N) → ℝ}
    {w : ∀ N, Fin (N_r N) → ℝ} {M_γ M_Φ M_w : ℝ}
    (hM_γ : 0 ≤ M_γ) (hM_Φ : 0 ≤ M_Φ) (hM_w : 0 ≤ M_w)
    (hγ : ∀ N i k, |γ N i k| ≤ M_γ) (hΦ : ∀ N i k k', |Φ N i k k'| ≤ M_Φ)
    (hw : ∀ N k, |w N k| ≤ M_w) :
    Matrix.IsWeakSingularValueCluster (fun N ↦ N_s N * N_r N)
      (fun N ↦ sigmaScattering (γ N) (Φ N) (w N)) 0 := by
  refine Matrix.isWeakSingularValueCluster_zero_of_schattenNorm_littleO two_pos ?_
  have hrate : Tendsto (fun N ↦ (M_γ * M_Φ * M_w) ^ 2 / (N_r N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hNr)
  refine isLittleO_schattenNorm_two_of_sq_le hrate ?_
  filter_upwards [hNr.eventually_gt_atTop 0] with N hNr_pos
  have hNr_ne : (N_r N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hNr_pos).ne'
  calc Matrix.schattenNorm 2 (sigmaScattering (γ N) (Φ N) (w N)) ^ 2
      ≤ (N_s N : ℝ) * (M_γ * M_Φ * M_w) ^ 2 :=
        schattenNorm_two_sq_sigmaScattering_le hM_γ hM_Φ hM_w (hγ N) (hΦ N) (hw N)
    _ = ((N_s N * N_r N : ℕ) : ℝ) * ((M_γ * M_Φ * M_w) ^ 2 / (N_r N : ℝ)) := by
        rw [Nat.cast_mul]; field_simp [hNr_ne]

/-- Weak eigenvalue clustering at `0` (`{Σ_N} ~_λ 0`) under bounded `γ, Φ, w` and `N_r → ∞`
(with arbitrary `N_s`), via uniform spectral norm boundedness `‖Σ_N‖ ≤ M_γ M_Φ M_w`. -/
theorem isWeakEigenvalueCluster_sigmaScattering_of_bounded {N_s N_r : ℕ → ℕ}
    (hNr : Tendsto N_r atTop atTop)
    {γ : ∀ N, Fin (N_s N) → Fin (N_r N) → ℝ}
    {Φ : ∀ N, Fin (N_s N) → Fin (N_r N) → Fin (N_r N) → ℝ}
    {w : ∀ N, Fin (N_r N) → ℝ} {M_γ M_Φ M_w : ℝ}
    (hM_γ : 0 ≤ M_γ) (hM_Φ : 0 ≤ M_Φ) (hM_w : 0 ≤ M_w)
    (hγ : ∀ N i k, |γ N i k| ≤ M_γ) (hΦ : ∀ N i k k', |Φ N i k k'| ≤ M_Φ)
    (hw : ∀ N k, |w N k| ≤ M_w) :
    Matrix.IsWeakEigenvalueCluster (fun N ↦ N_s N * N_r N)
      (fun N ↦ sigmaScattering (γ N) (Φ N) (w N)) 0 :=
  Matrix.isWeakEigenvalueCluster_zero_of_isWeakSingularValueCluster_of_norm_le
    (isWeakSingularValueCluster_sigmaScattering_of_bounded hNr hM_γ hM_Φ hM_w hγ hΦ hw)
    (Eventually.of_forall fun N ↦
      l2_opNorm_sigmaScattering_le hM_γ hM_Φ hM_w (hγ N) (hΦ N) (hw N))

/-- Measure-space distribution form of weak zero-clustering for `sigmaScattering`:
`{Σ_N} ~_σ (0, K)` and `{Σ_N} ~_λ (0, K)` on any positive finite measure space `(μ, K)` when
`γ, Φ, w` are uniformly bounded and `N_r → ∞`. -/
theorem hasDistrib_sigmaScattering_of_bounded {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {K : Set Ω} (hK_pos : 0 < μ K) (hK_top : μ K < ⊤)
    {N_s N_r : ℕ → ℕ} (hd : Tendsto (fun N ↦ N_s N * N_r N) atTop atTop)
    (hNr : Tendsto N_r atTop atTop)
    {γ : ∀ N, Fin (N_s N) → Fin (N_r N) → ℝ}
    {Φ : ∀ N, Fin (N_s N) → Fin (N_r N) → Fin (N_r N) → ℝ}
    {w : ∀ N, Fin (N_r N) → ℝ} {M_γ M_Φ M_w : ℝ}
    (hM_γ : 0 ≤ M_γ) (hM_Φ : 0 ≤ M_Φ) (hM_w : 0 ≤ M_w)
    (hγ : ∀ N i k, |γ N i k| ≤ M_γ) (hΦ : ∀ N i k k', |Φ N i k k'| ≤ M_Φ)
    (hw : ∀ N k, |w N k| ≤ M_w) :
    Matrix.HasSingularValueDistrib μ K (fun N ↦ N_s N * N_r N)
        (fun N ↦ sigmaScattering (γ N) (Φ N) (w N)) (fun _ ↦ 0) ∧
      Matrix.HasEigenvalueDistrib μ K (fun N ↦ N_s N * N_r N)
        (fun N ↦ sigmaScattering (γ N) (Φ N) (w N)) (fun _ ↦ 0) :=
  ⟨by
      have h := (Matrix.hasSingularValueDistrib_const_iff_isWeakSingularValueCluster
        hK_pos hK_top hd _ (c := (0 : ℝ)) le_rfl).mpr
        (isWeakSingularValueCluster_sigmaScattering_of_bounded
          hNr hM_γ hM_Φ hM_w hγ hΦ hw)
      simpa using h,
   (Matrix.hasEigenvalueDistrib_const_iff_isWeakEigenvalueCluster hK_pos hK_top hd _ 0).mpr
      (isWeakEigenvalueCluster_sigmaScattering_of_bounded
        hNr hM_γ hM_Φ hM_w hγ hΦ hw)⟩

/-- **Strong singular-value clustering of `sigmaScattering` at `0` in the bounded-`N_s` regime**:
when `N_s N ≤ S_max` is uniformly bounded and `γ, Φ, w` are uniformly bounded,
`‖Σ_N‖_{S,2} ≤ √S_max * M_γ * M_Φ * M_w = O(1)`, so `{Σ_N}` is strongly clustered at `0` in
singular values. -/
theorem isStrongSingularValueCluster_sigmaScattering_zero {N_s N_r : ℕ → ℕ}
    {S_max : ℕ} (hNs : ∀ᶠ N in atTop, N_s N ≤ S_max)
    {γ : ∀ N, Fin (N_s N) → Fin (N_r N) → ℝ}
    {Φ : ∀ N, Fin (N_s N) → Fin (N_r N) → Fin (N_r N) → ℝ}
    {w : ∀ N, Fin (N_r N) → ℝ} {M_γ M_Φ M_w : ℝ}
    (hM_γ : 0 ≤ M_γ) (hM_Φ : 0 ≤ M_Φ) (hM_w : 0 ≤ M_w)
    (hγ : ∀ N i k, |γ N i k| ≤ M_γ) (hΦ : ∀ N i k k', |Φ N i k k'| ≤ M_Φ)
    (hw : ∀ N k, |w N k| ≤ M_w) :
    Matrix.IsStrongSingularValueCluster (fun N ↦ N_s N * N_r N)
      (fun N ↦ sigmaScattering (γ N) (Φ N) (w N)) 0 := by
  refine Matrix.isStrongSingularValueCluster_zero_of_schattenNorm_le two_pos
    (C := Real.sqrt S_max * (M_γ * M_Φ * M_w)) ?_
  filter_upwards [hNs] with N hN
  refine (sq_le_sq₀ (Matrix.schattenNorm_nonneg 2 _) (by positivity)).mp ?_
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  exact (schattenNorm_two_sq_sigmaScattering_le hM_γ hM_Φ hM_w (hγ N) (hΦ N) (hw N)).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hN) (sq_nonneg _))

/-- **Strong eigenvalue clustering of `sigmaScattering` at `0` in the bounded-`N_s` regime**:
`{Σ_N}` is strongly clustered at `0` in eigenvalues when `N_s N ≤ S_max` and `γ, Φ, w` are
uniformly bounded. -/
theorem isStrongEigenvalueCluster_sigmaScattering_zero {N_s N_r : ℕ → ℕ}
    {S_max : ℕ} (hNs : ∀ᶠ N in atTop, N_s N ≤ S_max)
    {γ : ∀ N, Fin (N_s N) → Fin (N_r N) → ℝ}
    {Φ : ∀ N, Fin (N_s N) → Fin (N_r N) → Fin (N_r N) → ℝ}
    {w : ∀ N, Fin (N_r N) → ℝ} {M_γ M_Φ M_w : ℝ}
    (hM_γ : 0 ≤ M_γ) (hM_Φ : 0 ≤ M_Φ) (hM_w : 0 ≤ M_w)
    (hγ : ∀ N i k, |γ N i k| ≤ M_γ) (hΦ : ∀ N i k k', |Φ N i k k'| ≤ M_Φ)
    (hw : ∀ N k, |w N k| ≤ M_w) :
    Matrix.IsStrongEigenvalueCluster (fun N ↦ N_s N * N_r N)
      (fun N ↦ sigmaScattering (γ N) (Φ N) (w N)) 0 := by
  refine Matrix.isStrongEigenvalueCluster_zero_of_schattenNorm_le two_pos
    (C := Real.sqrt S_max * (M_γ * M_Φ * M_w)) ?_
  filter_upwards [hNs] with N hN
  refine (sq_le_sq₀ (Matrix.schattenNorm_nonneg 2 _) (by positivity)).mp ?_
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  exact (schattenNorm_two_sq_sigmaScattering_le hM_γ hM_Φ hM_w (hγ N) (hΦ N) (hw N)).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hN) (sq_nonneg _))

/-- **Symmetric similarity criterion for weak eigenvalue clustering of `sigmaScattering` with
unbounded `γ`**: when `γ > 0`, `w > 0`, `Φ` is symmetric, `{Γ_N}` is sparsely unbounded,
`N_r → ∞`, and `Φ, w` are uniformly bounded, `Σ_N` is diagonally similar to a Hermitian matrix
`H_N` that is zero-distributed (`~_σ 0`), yielding weak eigenvalue clustering `{Σ_N} ~_λ 0`
without any boundedness or `L²` assumption on `γ`. -/
theorem isWeakEigenvalueCluster_sigmaScattering_of_pos_symm {N_s N_r : ℕ → ℕ}
    (hd : Tendsto (fun N ↦ N_s N * N_r N) atTop atTop) (hNr : Tendsto N_r atTop atTop)
    {γ : ∀ N, Fin (N_s N) → Fin (N_r N) → ℝ}
    {Φ : ∀ N, Fin (N_s N) → Fin (N_r N) → Fin (N_r N) → ℝ}
    {w : ∀ N, Fin (N_r N) → ℝ} {M_Φ M_w : ℝ} (hM_w : 0 ≤ M_w)
    (hγ_pos : ∀ N i k, 0 < γ N i k) (hw_pos : ∀ N k, 0 < w N k)
    (hΦ_symm : ∀ N i k k', Φ N i k k' = Φ N i k' k)
    (hγ_su : Matrix.IsSparselyUnbounded (fun N ↦ N_s N * N_r N) (fun N ↦ gammaMatrix (γ N)))
    (hΦ : ∀ N i k k', |Φ N i k k'| ≤ M_Φ) (hw : ∀ N k, |w N k| ≤ M_w) :
    Matrix.IsWeakEigenvalueCluster (fun N ↦ N_s N * N_r N)
      (fun N ↦ sigmaScattering (γ N) (Φ N) (w N)) 0 := by
  let D_sqrt : ∀ N, Matrix (Fin (N_s N * N_r N)) (Fin (N_s N * N_r N)) ℝ := fun N ↦
    gammaMatrix fun i k ↦ Real.sqrt (γ N i k)
  let W_sqrt : ∀ N, Matrix (Fin (N_s N * N_r N)) (Fin (N_s N * N_r N)) ℝ := fun N ↦
    Matrix.diagonal fun p ↦ Real.sqrt (w N (finProdFinEquiv.symm p).2 / (N_r N : ℝ))
  let H : ∀ N, Matrix (Fin (N_s N * N_r N)) (Fin (N_s N * N_r N)) ℝ := fun N ↦
    ((sigmaSymmetrizer (hγ_pos N) (hw_pos N) : GL (Fin (N_s N * N_r N)) ℝ) :
        Matrix (Fin (N_s N * N_r N)) (Fin (N_s N * N_r N)) ℝ) *
      sigmaScattering (γ N) (Φ N) (w N) *
      (((sigmaSymmetrizer (hγ_pos N) (hw_pos N))⁻¹ : GL (Fin (N_s N * N_r N)) ℝ) :
        Matrix (Fin (N_s N * N_r N)) (Fin (N_s N * N_r N)) ℝ)
  have hD_su : Matrix.IsSparselyUnbounded (fun N ↦ N_s N * N_r N) D_sqrt := by
    have hdiag_gt (n : ℕ) (d : Fin n → ℝ) {R : ℝ} (hR : 0 ≤ R) :
        Matrix.singularValueCountGt (Matrix.diagonal d) R = #{i : Fin n | R < |d i|} := by
      classical
      have hgram : (Matrix.diagonal d)ᴴ * Matrix.diagonal d =
          Matrix.diagonal fun i : Fin n ↦ d i ^ 2 := by
        ext i j; by_cases hij : i = j <;> simp [hij, sq]
      have hcard_sv : Matrix.singularValueCountGt (Matrix.diagonal d) R =
          (Matrix.eigenvalueMultiset ((Matrix.diagonal d)ᴴ * Matrix.diagonal d)).countP
            fun z : ℂ ↦ R ^ 2 < z.re := by
        rw [Matrix.singularValueCountGt_def, eigenvalueMultiset_conjTranspose_mul_self,
          Multiset.countP_map, Finset.card_def, Finset.filter_val]
        congr 2; ext i
        simp only [Complex.ofReal_re]
        exact (sq_lt_sq₀ hR ((Matrix.diagonal d).toEuclideanLin.singularValues_nonneg i)).symm
      rw [hcard_sv, hgram, Matrix.eigenvalueMultiset_diagonal, Multiset.countP_map]
      conv_rhs => rw [Finset.card_def, Finset.filter_val]
      congr 2; ext i
      simp only [Complex.coe_algebraMap, Complex.ofReal_re, ← sq_abs (d i)]
      exact sq_lt_sq₀ hR (abs_nonneg _)
    rw [Matrix.isSparselyUnbounded_def] at hγ_su ⊢
    rcases hγ_su with ⟨r, hr, hbound⟩
    refine ⟨fun M ↦ r (M ^ 2), hr.comp (tendsto_pow_atTop (by decide : 2 ≠ 0)), fun M hM ↦ ?_⟩
    obtain ⟨nM, hnM⟩ := hbound (M ^ 2) (sq_pos_of_pos hM)
    refine ⟨nM, fun N hN ↦ ?_⟩
    have hD_eq : D_sqrt N = Matrix.diagonal fun p : Fin (N_s N * N_r N) ↦
        Real.sqrt (γ N (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2) := by
      dsimp [D_sqrt]; rw [gammaMatrix_def]
    have hΓ_eq : gammaMatrix (γ N) = Matrix.diagonal fun p : Fin (N_s N * N_r N) ↦
        γ N (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2 := by
      rw [gammaMatrix_def]
    have hcnt : Matrix.singularValueCountGt (D_sqrt N) M ≤
        Matrix.singularValueCountGt (gammaMatrix (γ N)) (M ^ 2) := by
      rw [hD_eq, hΓ_eq, hdiag_gt _ _ hM.le, hdiag_gt _ _ (sq_nonneg M)]
      refine Finset.card_le_card fun p hp ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      have hγp : 0 ≤ γ N (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2 :=
        (hγ_pos N (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2).le
      rw [abs_of_nonneg (Real.sqrt_nonneg _)] at hp
      rw [abs_of_nonneg hγp]
      calc M ^ 2 < (Real.sqrt (γ N (finProdFinEquiv.symm p).1
            (finProdFinEquiv.symm p).2)) ^ 2 := pow_lt_pow_left₀ hp hM.le (by decide)
        _ = γ N (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2 := Real.sq_sqrt hγp
    have hcnt_le : (Matrix.singularValueCountGt (D_sqrt N) M : ℝ) ≤
        (Matrix.singularValueCountGt (gammaMatrix (γ N)) (M ^ 2) : ℝ) := by
      exact_mod_cast hcnt
    exact (div_le_div_of_nonneg_right hcnt_le (Nat.cast_nonneg _)).trans (hnM N hN)
  have hW_zero : Matrix.IsZeroSingularValueDistrib (fun N ↦ N_s N * N_r N)
      (fun N ↦ W_sqrt N * psiMatrix (Φ N) * W_sqrt N) := by
    rw [Matrix.isZeroSingularValueDistrib_iff_isWeakSingularValueCluster_zero hd]
    refine Matrix.isWeakSingularValueCluster_zero_of_schattenNorm_littleO two_pos ?_
    have hrate : Tendsto (fun N ↦ (M_Φ * M_w) ^ 2 / (N_r N : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hNr)
    refine isLittleO_schattenNorm_two_of_sq_le hrate ?_
    filter_upwards [hNr.eventually_gt_atTop 0] with N hNr_pos
    have hNrR : (0 : ℝ) < N_r N := Nat.cast_pos.mpr hNr_pos
    rw [schattenNorm_two_sq_eq_sum_sq_real, ← finProdFinEquiv.sum_comp]
    simp_rw [← finProdFinEquiv.sum_comp]
    have hentry (i j : Fin (N_s N)) (k k' : Fin (N_r N)) :
        ((W_sqrt N * psiMatrix (Φ N) * W_sqrt N)
          (finProdFinEquiv (i, k)) (finProdFinEquiv (j, k'))) ^ 2 ≤
          if i = j then (M_Φ * M_w) ^ 2 / (N_r N : ℝ) ^ 2 else 0 := by
      simp only [W_sqrt, Matrix.diagonal_mul, Matrix.mul_diagonal, Equiv.symm_apply_apply,
        psiMatrix_apply]
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte]
        have hwk := hw_pos N k; have hwk' := hw_pos N k'
        have h1 : Real.sqrt (w N k / (N_r N : ℝ)) ^ 2 ≤ M_w / (N_r N : ℝ) := by
          rw [Real.sq_sqrt (div_nonneg hwk.le hNrR.le)]
          exact div_le_div_of_nonneg_right ((le_abs_self _).trans (hw N k)) hNrR.le
        have h2 : Real.sqrt (w N k' / (N_r N : ℝ)) ^ 2 ≤ M_w / (N_r N : ℝ) := by
          rw [Real.sq_sqrt (div_nonneg hwk'.le hNrR.le)]
          exact div_le_div_of_nonneg_right ((le_abs_self _).trans (hw N k')) hNrR.le
        have h3 : (Φ N i k k') ^ 2 ≤ M_Φ ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hΦ N i k k') 2
        calc (Real.sqrt (w N k / (N_r N : ℝ)) * Φ N i k k' *
                Real.sqrt (w N k' / (N_r N : ℝ))) ^ 2
            = Real.sqrt (w N k / (N_r N : ℝ)) ^ 2 * (Φ N i k k') ^ 2 *
                Real.sqrt (w N k' / (N_r N : ℝ)) ^ 2 := by ring
          _ ≤ (M_w / (N_r N : ℝ)) * M_Φ ^ 2 * (M_w / (N_r N : ℝ)) :=
              mul_le_mul (mul_le_mul h1 h3 (sq_nonneg _) (div_nonneg hM_w hNrR.le))
                h2 (sq_nonneg _) (mul_nonneg (div_nonneg hM_w hNrR.le) (sq_nonneg _))
          _ = (M_Φ * M_w) ^ 2 / (N_r N : ℝ) ^ 2 := by ring
      · simp [hij]
    calc ∑ ik : Fin (N_s N) × Fin (N_r N), ∑ jk' : Fin (N_s N) × Fin (N_r N),
            ((W_sqrt N * psiMatrix (Φ N) * W_sqrt N)
              (finProdFinEquiv ik) (finProdFinEquiv jk')) ^ 2
        ≤ ∑ ik : Fin (N_s N) × Fin (N_r N), ∑ jk' : Fin (N_s N) × Fin (N_r N),
            (if ik.1 = jk'.1 then (M_Φ * M_w) ^ 2 / (N_r N : ℝ) ^ 2 else 0) :=
          Finset.sum_le_sum fun ⟨i, k⟩ _ ↦ Finset.sum_le_sum fun ⟨j, k'⟩ _ ↦ hentry i j k k'
      _ = ∑ i : Fin (N_s N), ∑ _k : Fin (N_r N), ∑ _k' : Fin (N_r N),
            (M_Φ * M_w) ^ 2 / (N_r N : ℝ) ^ 2 := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Fintype.sum_prod_type]; dsimp only
          rw [Finset.sum_eq_single i
            (fun j _ hij ↦ by simp [Ne.symm hij]) (fun h ↦ absurd (Finset.mem_univ i) h)]
          simp
      _ = (N_s N : ℝ) * (M_Φ * M_w) ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hNrR.ne']
      _ = ((N_s N * N_r N : ℕ) : ℝ) * ((M_Φ * M_w) ^ 2 / (N_r N : ℝ)) := by
          rw [Nat.cast_mul]; field_simp [hNrR.ne']
  have hH_eq (N : ℕ) : H N = D_sqrt N * (W_sqrt N * psiMatrix (Φ N) * W_sqrt N) * D_sqrt N := by
    ext p q
    obtain ⟨⟨i, k⟩, rfl⟩ := finProdFinEquiv.surjective p
    obtain ⟨⟨j, k'⟩, rfl⟩ := finProdFinEquiv.surjective q
    have hL := sigmaSymmetrizer_coe (hγ_pos N) (hw_pos N)
    have hR := sigmaSymmetrizer_inv_coe (hγ_pos N) (hw_pos N)
    dsimp [H]; rw [hL, hR]; dsimp [D_sqrt, W_sqrt]; rw [gammaMatrix_def]
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Equiv.symm_apply_apply,
      sigmaScattering_apply, psiMatrix_apply]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]
      rcases Nat.eq_zero_or_pos (N_r N) with h0 | hNr_pos
      · exact Fin.elim0 (h0 ▸ k)
      · have hNrR : (0 : ℝ) < N_r N := Nat.cast_pos.mpr hNr_pos
        have hγk := hγ_pos N i k; have hγk' := hγ_pos N i k'
        have hwk := hw_pos N k; have hwk' := hw_pos N k'
        rw [Real.sqrt_div hwk.le, Real.sqrt_div hγk'.le, Real.sqrt_div hwk.le,
          Real.sqrt_div hwk'.le]
        have hg1 : γ N i k = Real.sqrt (γ N i k) * Real.sqrt (γ N i k) :=
          (Real.mul_self_sqrt hγk.le).symm
        have hu2 : w N k' = Real.sqrt (w N k') * Real.sqrt (w N k') :=
          (Real.mul_self_sqrt hwk'.le).symm
        have hnr : (N_r N : ℝ) = Real.sqrt (N_r N : ℝ) * Real.sqrt (N_r N : ℝ) :=
          (Real.mul_self_sqrt hNrR.le).symm
        rw [show γ N i k * Φ N i k k' * w N k' =
            (Real.sqrt (γ N i k) * Real.sqrt (γ N i k)) * Φ N i k k' *
              (Real.sqrt (w N k') * Real.sqrt (w N k')) by rw [← hg1, ← hu2]]
        conv_lhs => rw [hnr]
        field_simp [(Real.sqrt_ne_zero'.mpr hγk), (Real.sqrt_ne_zero'.mpr hwk'),
          (Real.sqrt_ne_zero'.mpr hNrR)]
    · simp [hij]
  have hH_zero : Matrix.IsZeroSingularValueDistrib (fun N ↦ N_s N * N_r N) H := by
    have h1 := (hW_zero.mul_left_of_isSparselyUnbounded hD_su).mul_right_of_isSparselyUnbounded
      hD_su
    have hfun : (fun N ↦ D_sqrt N * (W_sqrt N * psiMatrix (Φ N) * W_sqrt N) * D_sqrt N) = H :=
      funext fun N ↦ (hH_eq N).symm
    exact hfun ▸ h1
  have hH_weak : Matrix.IsWeakSingularValueCluster (fun N ↦ N_s N * N_r N) H 0 :=
    (Matrix.isZeroSingularValueDistrib_iff_isWeakSingularValueCluster_zero hd H).mp hH_zero
  rw [Matrix.isWeakEigenvalueCluster_def]
  intro ε hε
  refine (hH_weak ε hε).congr fun N ↦ ?_
  have heig : Matrix.eigenvalueCountOut 0 ε (sigmaScattering (γ N) (Φ N) (w N)) =
      Matrix.eigenvalueCountOut 0 ε (H N) := by
    dsimp [H]
    rw [Matrix.eigenvalueCountOut_def, Matrix.eigenvalueCountOut_def,
      Matrix.eigenvalueMultiset_conj]
  rw [heig, eigenvalueCountOut_zero_eq_singularValueCountOut_of_isHermitian
    (isHermitian_conj_sigmaScattering (hΦ_symm N) (hγ_pos N) (hw_pos N)) hε.le]

/-- **Failure of strong zero-clustering for `sigmaScattering` under simultaneous refinement**:
for `N_s(N) = N + 2 ≥ 2`, even `N_r(N) = 2 * (N + 1)`, strictly increasing total dimension
`d(N) = N_s(N) * N_r(N)`, constant subcritical scattering ratio `γ ≡ gammaCoeff 1 2 = 1 / 4`
(`0 < γ ≤ 1 / 2`), constant symmetric kernel `Φ ≡ 1`, and positive quadrature weights `w ≡ 2`
satisfying `(1 / N_r(N)) ∑_k w_k = 2`, we have `‖Σ_N‖_{S,2}² = (N + 2) / 4 → ∞`, and `Σ_N` has at
least `N + 2` eigenvalues and `N + 2` singular values at distance `≥ 1 / 4` from `0` (equal to
`1 / 2`), so neither `IsStrongEigenvalueCluster d S 0` nor `IsStrongSingularValueCluster d S 0`
holds. -/
theorem not_isStrongCluster_sigmaScattering_unbounded_Ns :
    let N_s : ℕ → ℕ := fun N ↦ N + 2
    let N_r : ℕ → ℕ := fun N ↦ 2 * (N + 1)
    let d : ℕ → ℕ := fun N ↦ N_s N * N_r N
    let γ : ∀ N, Fin (N_s N) → Fin (N_r N) → ℝ := fun _ _ _ ↦ gammaCoeff 1 2
    let Φ : ∀ N, Fin (N_s N) → Fin (N_r N) → Fin (N_r N) → ℝ := fun _ _ _ _ ↦ 1
    let w : ∀ N, Fin (N_r N) → ℝ := fun _ _ ↦ 2
    let S : ∀ N, Matrix (Fin (d N)) (Fin (d N)) ℝ :=
      fun N ↦ sigmaScattering (γ N) (Φ N) (w N)
    StrictMono d ∧
      (∀ N i k, 0 < γ N i k ∧ γ N i k ≤ 1 / 2) ∧
      (∀ N, (1 / (N_r N : ℝ)) * ∑ k : Fin (N_r N), w N k = 2) ∧
      (∀ N, Matrix.schattenNorm 2 (S N) ^ 2 = ((N : ℝ) + 2) / 4) ∧
      (∀ N, N + 2 ≤ Matrix.eigenvalueCountOut 0 (1 / 4) (S N)) ∧
      (∀ N, N + 2 ≤ Matrix.singularValueCountOut 0 (1 / 4) (S N)) ∧
      ¬ Matrix.IsStrongEigenvalueCluster d S 0 ∧
      ¬ Matrix.IsStrongSingularValueCluster d S 0 := by
  intro N_s N_r d γ Φ w S
  have hd_mono : StrictMono d := by
    intro a b hab
    dsimp [d, N_s, N_r]
    nlinarith
  have hγ_phys : ∀ N i k, 0 < γ N i k ∧ γ N i k ≤ 1 / 2 := fun _ _ _ ↦
    ⟨gammaCoeff_pos zero_lt_one two_pos, gammaCoeff_le_half two_pos (by norm_num)⟩
  have hNr_pos (N : ℕ) : 0 < N_r N := by dsimp [N_r]; omega
  have hNr_ne (N : ℕ) : (N_r N : ℝ) ≠ 0 := (Nat.cast_pos.mpr (hNr_pos N)).ne'
  have hw_sum (N : ℕ) : (1 / (N_r N : ℝ)) * ∑ k : Fin (N_r N), w N k = 2 := by
    have hNr := hNr_ne N
    simp only [w, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hNr]
  have hblock_entry (N : ℕ) (i : Fin (N_s N)) (k k' : Fin (N_r N)) :
      scatteringBlock (γ N i) (Φ N i) (w N) k k' = (1 / 2 : ℝ) / (N_r N : ℝ) := by
    rw [scatteringBlock_apply]
    dsimp [γ, Φ, w]
    rw [gammaCoeff_def]
    ring
  have hblock_norm_sq (N : ℕ) (i : Fin (N_s N)) :
      Matrix.schattenNorm 2 (scatteringBlock (γ N i) (Φ N i) (w N)) ^ 2 = 1 / 4 := by
    rw [schattenNorm_two_sq_eq_sum_sq_real]
    simp_rw [hblock_entry N i]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hNr := hNr_ne N
    field_simp [hNr]
    ring
  have hfrob (N : ℕ) : Matrix.schattenNorm 2 (S N) ^ 2 = ((N : ℝ) + 2) / 4 := by
    dsimp [S]
    rw [schattenNorm_two_sq_sigmaScattering]
    simp_rw [hblock_norm_sq N]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, N_s]
    push_cast
    ring
  have hB_half_eig (N : ℕ) (i : Fin (N_s N)) :
      (1 / 2 : ℂ) ∈ Matrix.eigenvalueMultiset (scatteringBlock (γ N i) (Φ N i) (w N)) := by
    rw [Matrix.eigenvalueMultiset_def, Polynomial.mem_roots
      (Matrix.charpoly_monic _).ne_zero, Polynomial.IsRoot, Matrix.eval_charpoly]
    let B := (scatteringBlock (γ N i) (Φ N i) (w N)).map (algebraMap ℝ ℂ)
    let v : Fin (N_r N) → ℂ := fun _ ↦ 1
    let k0 : Fin (N_r N) := ⟨0, hNr_pos N⟩
    have hv : v ≠ 0 := fun h ↦ by simpa [v] using congrArg (fun f ↦ f k0) h
    have hmul : (Matrix.scalar (Fin (N_r N)) (1 / 2 : ℂ) - B) *ᵥ v = 0 := by
      ext k
      have hNr : (N_r N : ℂ) ≠ 0 := by exact_mod_cast (hNr_pos N).ne'
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, Matrix.sub_apply, Matrix.scalar_apply,
        Matrix.diagonal_apply, B, Matrix.map_apply, Complex.coe_algebraMap, hblock_entry N i,
        v, mul_one, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      push_cast
      field_simp [hNr]
      ring
    exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv, hmul⟩
  have hB_norm (N : ℕ) (i : Fin (N_s N)) :
      1 / 2 ≤ ‖scatteringBlock (γ N i) (Φ N i) (w N)‖ := by
    let u : EuclideanSpace ℝ (Fin (N_r N)) := WithLp.toLp 2 (fun _ ↦ 1)
    let k0 : Fin (N_r N) := ⟨0, hNr_pos N⟩
    have hu_pos : 0 < ‖u‖ := by
      rw [norm_pos_iff]; intro h
      have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin (N_r N)) ↦ x.ofLp k0) h
      simp [u] at h0
    have hmul : (scatteringBlock (γ N i) (Φ N i) (w N)).toEuclideanLin u = (1 / 2 : ℝ) • u := by
      apply PiLp.ext; intro k
      have hNr := hNr_ne N
      change ∑ k' : Fin (N_r N), scatteringBlock (γ N i) (Φ N i) (w N) k k' * 1 = (1 / 2 : ℝ) * 1
      simp only [hblock_entry N i, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      field_simp [hNr]
    have hnorm := Matrix.l2_opNorm_mulVec (scatteringBlock (γ N i) (Φ N i) (w N)) u
    have hnorm_lhs : ‖(EuclideanSpace.equiv (Fin (N_r N)) ℝ).symm
        (scatteringBlock (γ N i) (Φ N i) (w N) *ᵥ u.ofLp)‖ = (1 / 2 : ℝ) * ‖u‖ := by
      change ‖(scatteringBlock (γ N i) (Φ N i) (w N)).toEuclideanLin u‖ = (1 / 2 : ℝ) * ‖u‖
      rw [hmul, norm_smul, Real.norm_of_nonneg (by norm_num)]
    rw [hnorm_lhs] at hnorm
    exact le_of_mul_le_mul_right hnorm hu_pos
  have hS_re (N : ℕ) : S N = Matrix.reindex
      ((Equiv.prodComm (Fin (N_r N)) (Fin (N_s N))).trans finProdFinEquiv)
      ((Equiv.prodComm (Fin (N_r N)) (Fin (N_s N))).trans finProdFinEquiv)
      (Matrix.blockDiagonal fun i : Fin (N_s N) ↦ scatteringBlock (γ N i) (Φ N i) (w N)) :=
    sigmaScattering_eq_blockDiagonal (γ N) (Φ N) (w N)
  have heig_cnt (N : ℕ) : N + 2 ≤ Matrix.eigenvalueCountOut 0 (1 / 4) (S N) := by
    rw [Matrix.eigenvalueCountOut_def, hS_re N, Matrix.eigenvalueMultiset_reindex,
      Matrix.eigenvalueMultiset_blockDiagonal, multiset_countP_sum]
    calc N + 2 = ∑ _i : Fin (N_s N), 1 := by simp [N_s]
      _ ≤ ∑ i : Fin (N_s N),
            (Matrix.eigenvalueMultiset (scatteringBlock (γ N i) (Φ N i) (w N))).countP
              fun z ↦ ¬ dist z 0 < 1 / 4 :=
          Finset.sum_le_sum fun i _ ↦
            Multiset.countP_pos_of_mem (hB_half_eig N i) (by norm_num [dist_zero_right])
  have hsv_cnt (N : ℕ) : N + 2 ≤ Matrix.singularValueCountOut 0 (1 / 4) (S N) := by
    let e1 : Fin (N_r N) × Fin (N_s N) ≃ Fin (N_r N * N_s N) := finProdFinEquiv
    let e2 : Fin (N_r N * N_s N) ≃ Fin (d N) :=
      e1.symm.trans ((Equiv.prodComm (Fin (N_r N)) (Fin (N_s N))).trans finProdFinEquiv)
    have hS_re2 : S N = Matrix.reindex e2 e2
        (Matrix.reindex e1 e1
          (Matrix.blockDiagonal fun i : Fin (N_s N) ↦ scatteringBlock (γ N i) (Φ N i) (w N))) := by
      ext p q
      simp only [hS_re N, Matrix.reindex_apply, Matrix.submatrix_apply, e2,
        Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.symm_apply_apply]
    rw [hS_re2, singularValueCountOut_zero_reindex,
      singularValueCountOut_zero_blockDiagonal _ (by norm_num)]
    calc N + 2 = ∑ _i : Fin (N_s N), 1 := by simp [N_s]
      _ ≤ ∑ i : Fin (N_s N),
            Matrix.singularValueCountOut 0 (1 / 4) (scatteringBlock (γ N i) (Φ N i) (w N)) :=
          Finset.sum_le_sum fun i _ ↦
            one_le_singularValueCountOut_of_le_l2_opNorm (hNr_pos N)
              (by linarith [hB_norm N i])
  refine ⟨hd_mono, hγ_phys, hw_sum, hfrob, heig_cnt, hsv_cnt, ?_, ?_⟩
  · intro hstrong
    obtain ⟨q, hq⟩ := (Matrix.isStrongEigenvalueCluster_iff_forall.mp hstrong) (1 / 4) (by norm_num)
    have hq' := hq q; have hc := heig_cnt q; omega
  · intro hstrong
    obtain ⟨q, hq⟩ := (Matrix.isStrongSingularValueCluster_iff_forall.mp hstrong) (1 / 4)
      (by norm_num)
    have hq' := hq q; have hc := hsv_cnt q; omega

end Main2

end Papers.arxiv_2602_21958

end
