module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Druskin, Shari Moskow, Mikhail
   Zaslavsky, "Data generated internal solutions for the plasma wave equation: error bounds and
   numerical experiments in two dimensions", arXiv:2608.04989, https://arxiv.org/abs/2608.04989.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Analysis.Matrix.Perturbation
public import PaperLib.Analysis.Matrix.PosSemidefProjection
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Papers.arxiv_2608_04989.Defs

import TauCeti.Analysis.Matrix.FunctionalCalculus

/-!
# Noisy Response Model, Matrix Regularizations, and Reconstruction Error Metrics

Additive RMS-scaled boundary response noise, reciprocity symmetrization, discrete-sample MIMO data
Gramians, diagonal-shift and eigenvalue-floor regularizations of indefinite noisy Gramians,
regularized Cholesky reconstructions, and quadrature-weighted relative error metrics.

## Main declarations

- **Noisy response and discrete MIMO Gramians**: `rmsResponseAmplitude`, `noisyResponse`,
  `integral_noisyResponse_eq`, `symmetrizeResponse`, `discreteBlockDataGramian`,
  `discreteTimeMajorGramian`, `discreteBlockDataGramian_eq_blockDataGramian`,
  `exists_noisy_gramian_not_posSemidef`.
- **Diagonal-shift regularization**: `diagonalShiftReg`, `minDiagonalShift`,
  `toEuclideanLin_diagonalShiftReg_of_apply_eq_smul`, `posDef_diagonalShiftReg_iff`,
  `posDef_diagonalShiftReg`.
- **Eigenvalue floor and Higham PSD bridge**: `eigenvalueFloorThreshold`, `eigenvalueFloorReg`,
  `eigenvalueFloorReg_eq_eigenvectorUnitary`, `posDef_eigenvalueFloorReg`,
  `toEuclideanLin_eigenvalueFloorReg_eq_of_threshold_le`, `l2CondNumber_eigenvalueFloorReg_le`,
  `posSemidef_eigenvalueFloorReg_sub_posSemidefPart`,
  `opNorm_toEuclideanCLM_eigenvalueFloorReg_sub_posSemidefPart_le`,
  `frobenius_norm_eigenvalueFloorReg_sub_posSemidefPart_le`,
  `tendsto_eigenvalueFloorReg_posSemidefPart`.
- **Regularized reconstructions and metrics**: `diagShiftSolutions`, `eigenvalueFloorSolutions`,
  `aggRelError`, `snapshotRelError`, `dgBgRatio`, `dgBgRatio_lt_one_iff`.

## Source correspondence

`plasma_internal_solutions_2d_updated.tex` (`arXiv:2608.04989`):
Section 5 (`\label{sec:noise}`, eq. `\label{eq:noisy-response}`, §§5.1–5.2) and Subsection 6.1
(`\label{subsec:bestapprox}`, metrics $E_{\mathrm{agg}}$, $E_{\mathrm{rel}}$, $E_{\mathrm{DG/BG}}$).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_04989

open scoped InnerProductSpace Matrix

/-! ### Noisy Boundary Response Model, Symmetrization, and Discrete MIMO Data Gramians -/

section NoisyResponseAndGramian

/-- Root-mean-square amplitude $\sigma_F = \bigl(\frac{1}{n_b^2 n_t} \sum_{j=0}^{n_t - 1}
\sum_{\ell, m} (F_j)_{\ell m}^2\bigr)^{1/2}$ of `n_t` matrix-valued boundary response samples. -/
noncomputable def rmsResponseAmplitude (n_t : ℕ) {n_b : ℕ}
    (F : ℕ → Matrix (Fin n_b) (Fin n_b) ℝ) : ℝ :=
  Real.sqrt ((1 / ((n_b : ℝ) ^ 2 * (n_t : ℝ))) *
    ∑ j ∈ Finset.range n_t, ∑ ℓ : Fin n_b, ∑ m : Fin n_b, (F j ℓ m) ^ 2)
theorem rmsResponseAmplitude_def (n_t : ℕ) {n_b : ℕ} (F : ℕ → Matrix (Fin n_b) (Fin n_b) ℝ) :
    rmsResponseAmplitude n_t F = Real.sqrt ((1 / ((n_b : ℝ) ^ 2 * (n_t : ℝ))) *
      ∑ j ∈ Finset.range n_t, ∑ ℓ : Fin n_b, ∑ m : Fin n_b, (F j ℓ m) ^ 2) := by rfl
theorem rmsResponseAmplitude_nonneg (n_t : ℕ) {n_b : ℕ}
    (F : ℕ → Matrix (Fin n_b) (Fin n_b) ℝ) : 0 ≤ rmsResponseAmplitude n_t F :=
  Real.sqrt_nonneg _
/-- Positive homogeneity of the root-mean-square response amplitude under scalar rescaling. -/
@[simp, grind =] theorem rmsResponseAmplitude_smul (n_t : ℕ) {n_b : ℕ} (c : ℝ)
    (F : ℕ → Matrix (Fin n_b) (Fin n_b) ℝ) :
    rmsResponseAmplitude n_t (c • F) = |c| * rmsResponseAmplitude n_t F := by
  rw [rmsResponseAmplitude_def, rmsResponseAmplitude_def]
  have hsum : (∑ j ∈ Finset.range n_t, ∑ ℓ : Fin n_b, ∑ m : Fin n_b, ((c • F) j ℓ m) ^ 2) =
      c ^ 2 * ∑ j ∈ Finset.range n_t, ∑ ℓ : Fin n_b, ∑ m : Fin n_b, (F j ℓ m) ^ 2 := by
    simp only [Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
  rw [hsum, ← mul_left_comm (c ^ 2), Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]
/-- For `0 < n_t` and `0 < n_b` (guarding division by `n_b^2 * n_t`), `rmsResponseAmplitude n_t F`
vanishes if and only if every response sample `F j` with `j < n_t` is zero. -/
theorem rmsResponseAmplitude_eq_zero_iff {n_t n_b : ℕ} (hnt : 0 < n_t) (hnb : 0 < n_b)
    (F : ℕ → Matrix (Fin n_b) (Fin n_b) ℝ) :
    rmsResponseAmplitude n_t F = 0 ↔ ∀ j < n_t, F j = 0 := by
  have hden : 0 < (n_b : ℝ) ^ 2 * (n_t : ℝ) := by positivity
  have hnn : 0 ≤ ∑ j ∈ Finset.range n_t, ∑ ℓ : Fin n_b, ∑ m : Fin n_b, (F j ℓ m) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [rmsResponseAmplitude_def, Real.sqrt_eq_zero (mul_nonneg (one_div_nonneg.mpr hden.le) hnn),
    mul_eq_zero]
  refine ⟨fun h j hj ↦ ?_, fun h ↦ Or.inr (Finset.sum_eq_zero fun j hj ↦ ?_)⟩
  · have hj0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp
      (h.resolve_left (one_div_pos.mpr hden).ne') j (Finset.mem_range.mpr hj)
    ext ℓ m
    have hℓ0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp hj0 ℓ (Finset.mem_univ ℓ)
    exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp
      hℓ0 m (Finset.mem_univ m))
  · rw [h j (Finset.mem_range.mp hj)]; simp

/-- Additive root-mean-square scaled noisy boundary response samples
$F^\delta_j = F_j + \delta \sigma_F \eta_j$. -/
noncomputable def noisyResponse (n_t : ℕ) {n_b : ℕ} (F : ℕ → Matrix (Fin n_b) (Fin n_b) ℝ)
    (δ : ℝ) (η : ℕ → Matrix (Fin n_b) (Fin n_b) ℝ) (j : ℕ) : Matrix (Fin n_b) (Fin n_b) ℝ :=
  F j + (δ * rmsResponseAmplitude n_t F) • η j
theorem noisyResponse_def (n_t : ℕ) {n_b : ℕ} (F : ℕ → Matrix (Fin n_b) (Fin n_b) ℝ) (δ : ℝ)
    (η : ℕ → Matrix (Fin n_b) (Fin n_b) ℝ) (j : ℕ) :
    noisyResponse n_t F δ η j = F j + (δ * rmsResponseAmplitude n_t F) • η j := by rfl
@[simp, grind =] theorem noisyResponse_apply (n_t : ℕ) {n_b : ℕ}
    (F : ℕ → Matrix (Fin n_b) (Fin n_b) ℝ) (δ : ℝ) (η : ℕ → Matrix (Fin n_b) (Fin n_b) ℝ)
    (j : ℕ) (ℓ m : Fin n_b) :
    noisyResponse n_t F δ η j ℓ m = F j ℓ m + δ * rmsResponseAmplitude n_t F * η j ℓ m := by rfl
@[simp, grind =] theorem noisyResponse_zero_noise (n_t : ℕ) {n_b : ℕ}
    (F η : ℕ → Matrix (Fin n_b) (Fin n_b) ℝ) : noisyResponse n_t F 0 η = F := by ext j ℓ m; simp
theorem noisyResponse_eta_add (n_t : ℕ) {n_b : ℕ} (F : ℕ → Matrix (Fin n_b) (Fin n_b) ℝ)
    (δ : ℝ) (η₁ η₂ : ℕ → Matrix (Fin n_b) (Fin n_b) ℝ) (j : ℕ) :
    noisyResponse n_t F δ (η₁ + η₂) j - F j =
      (noisyResponse n_t F δ η₁ j - F j) + (noisyResponse n_t F δ η₂ j - F j) := by
  simp only [noisyResponse_def, Pi.add_apply, add_sub_cancel_left, smul_add]
theorem noisyResponse_smul_eta (n_t : ℕ) {n_b : ℕ} (F : ℕ → Matrix (Fin n_b) (Fin n_b) ℝ)
    (δ c : ℝ) (η : ℕ → Matrix (Fin n_b) (Fin n_b) ℝ) (j : ℕ) :
    noisyResponse n_t F δ (c • η) j = noisyResponse n_t F (c * δ) η j := by
  ext ℓ m; simp only [noisyResponse_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]; ring
/-- Measure-theoretic unbiasedness of `noisyResponse` under integrable zero-mean perturbations. -/
theorem integral_noisyResponse_eq {Ω : Type*} [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
    (n_t : ℕ) {n_b : ℕ} (F : ℕ → Matrix (Fin n_b) (Fin n_b) ℝ) (δ : ℝ)
    {η : Ω → ℕ → Matrix (Fin n_b) (Fin n_b) ℝ} {j : ℕ} {ℓ m : Fin n_b}
    (h_int : MeasureTheory.Integrable (fun ω ↦ η ω j ℓ m) μ) (h_mean : ∫ ω, η ω j ℓ m ∂μ = 0) :
    ∫ ω, noisyResponse n_t F δ (η ω) j ℓ m ∂μ = F j ℓ m := by
  simp only [noisyResponse_apply]
  rw [MeasureTheory.integral_add (MeasureTheory.integrable_const (F j ℓ m))
    (h_int.const_mul (δ * rmsResponseAmplitude n_t F)), MeasureTheory.integral_const,
    MeasureTheory.probReal_univ, one_smul, MeasureTheory.integral_const_mul, h_mean, mul_zero,
    add_zero]

/-- Symmetric part $\frac{1}{2}(M + M^\top)$ enforcing reciprocity on a response matrix. -/
noncomputable def symmetrizeResponse {K : Type*} (M : Matrix K K ℝ) : Matrix K K ℝ :=
  (1 / 2 : ℝ) • (M + Mᵀ)
theorem symmetrizeResponse_def {K : Type*} (M : Matrix K K ℝ) :
    symmetrizeResponse M = (1 / 2 : ℝ) • (M + Mᵀ) := by rfl
@[simp, grind =] theorem symmetrizeResponse_apply {K : Type*} (M : Matrix K K ℝ) (ℓ m : K) :
    symmetrizeResponse M ℓ m = (1 / 2 : ℝ) * (M ℓ m + M m ℓ) := by rfl
theorem isSymm_symmetrizeResponse {K : Type*} (M : Matrix K K ℝ) :
    (symmetrizeResponse M).IsSymm := by
  ext ℓ m; simp only [Matrix.transpose_apply, symmetrizeResponse_apply]; ring
theorem symmetrizeResponse_eq_self_of_isSymm {K : Type*} {M : Matrix K K ℝ} (hM : M.IsSymm) :
    symmetrizeResponse M = M := by
  ext ℓ m; simp only [symmetrizeResponse_apply, hM.apply m ℓ]; ring
@[simp] theorem symmetrizeResponse_eq_self_iff {K : Type*} {M : Matrix K K ℝ} :
    symmetrizeResponse M = M ↔ M.IsSymm :=
  ⟨fun h ↦ h ▸ isSymm_symmetrizeResponse M, symmetrizeResponse_eq_self_of_isSymm⟩
@[simp, grind =] theorem symmetrizeResponse_idem {K : Type*} (M : Matrix K K ℝ) :
    symmetrizeResponse (symmetrizeResponse M) = symmetrizeResponse M :=
  symmetrizeResponse_eq_self_of_isSymm (isSymm_symmetrizeResponse M)

/-- Discrete-sample MIMO block data Gramian $M_{(i,\ell),(j,m)} = \frac{1}{2}((F_{|i - j|})_{\ell m}
+ (F_{i + j})_{\ell m})$ assembled directly from discrete time samples `F : ℕ → Matrix K K ℝ`. -/
noncomputable def discreteBlockDataGramian {K : Type*} (F : ℕ → Matrix K K ℝ) (n_t : ℕ) :
    Matrix (Fin n_t × K) (Fin n_t × K) ℝ :=
  Matrix.of fun p q ↦ (1 / 2 : ℝ) *
    (F (Int.natAbs ((p.1 : ℤ) - (q.1 : ℤ))) p.2 q.2 + F ((p.1 : ℕ) + (q.1 : ℕ)) p.2 q.2)
theorem discreteBlockDataGramian_def {K : Type*} (F : ℕ → Matrix K K ℝ) (n_t : ℕ) :
    discreteBlockDataGramian F n_t = Matrix.of fun p q ↦ (1 / 2 : ℝ) *
      (F (Int.natAbs ((p.1 : ℤ) - (q.1 : ℤ))) p.2 q.2 + F ((p.1 : ℕ) + (q.1 : ℕ)) p.2 q.2) := by
  rfl
@[simp, grind =] theorem discreteBlockDataGramian_apply {K : Type*} (F : ℕ → Matrix K K ℝ)
    (n_t : ℕ) (p q : Fin n_t × K) : discreteBlockDataGramian F n_t p q = (1 / 2 : ℝ) *
      (F (Int.natAbs ((p.1 : ℤ) - (q.1 : ℤ))) p.2 q.2 + F ((p.1 : ℕ) + (q.1 : ℕ)) p.2 q.2) := by
  rfl

/-- Flattened `N × N` (`N = n_t * n_b`) discrete-sample MIMO data Gramian in time-major order. -/
noncomputable def discreteTimeMajorGramian {n_b : ℕ}
    (F : ℕ → Matrix (Fin n_b) (Fin n_b) ℝ) (n_t : ℕ) :
    Matrix (Fin (n_t * n_b)) (Fin (n_t * n_b)) ℝ :=
  Matrix.reindex (timeMajorEquiv n_t n_b) (timeMajorEquiv n_t n_b) (discreteBlockDataGramian F n_t)
theorem discreteTimeMajorGramian_def {n_b : ℕ} (F : ℕ → Matrix (Fin n_b) (Fin n_b) ℝ) (n_t : ℕ) :
    discreteTimeMajorGramian F n_t = Matrix.reindex (timeMajorEquiv n_t n_b)
      (timeMajorEquiv n_t n_b) (discreteBlockDataGramian F n_t) := by rfl
@[simp, grind =] theorem discreteTimeMajorGramian_apply {n_b : ℕ}
    (F : ℕ → Matrix (Fin n_b) (Fin n_b) ℝ) (n_t : ℕ) (a c : Fin (n_t * n_b)) :
    discreteTimeMajorGramian F n_t a c = discreteBlockDataGramian F n_t
      ((timeMajorEquiv n_t n_b).symm a) ((timeMajorEquiv n_t n_b).symm c) := by rfl

/-- Exact consistency of `discreteBlockDataGramian` with `blockDataGramian` at samples `k * τ`. -/
theorem discreteBlockDataGramian_eq_blockDataGramian {K : Type*} (F : ℝ → Matrix K K ℝ)
    (τ : ℝ) (n_t : ℕ) :
    discreteBlockDataGramian (fun k : ℕ ↦ F ((k : ℝ) * τ)) n_t = blockDataGramian F τ n_t := by
  ext p q; simp only [discreteBlockDataGramian_apply, blockDataGramian_apply]
  have habs : ((Int.natAbs ((p.1 : ℤ) - (q.1 : ℤ)) : ℕ) : ℝ) = |((p.1 : ℕ) : ℝ) - (q.1 : ℕ)| := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, Int.cast_sub, Int.cast_natCast,
      Int.cast_natCast]
  rw [habs, Nat.cast_add]
/-- Exact consistency of `discreteTimeMajorGramian` with `timeMajorBlockGramian`. -/
theorem discreteTimeMajorGramian_eq_timeMajorBlockGramian {n_b : ℕ}
    (F : ℝ → Matrix (Fin n_b) (Fin n_b) ℝ) (τ : ℝ) (n_t : ℕ) :
    discreteTimeMajorGramian (fun k : ℕ ↦ F ((k : ℝ) * τ)) n_t =
      timeMajorBlockGramian F τ n_t := by
  rw [discreteTimeMajorGramian_def, timeMajorBlockGramian_def,
    discreteBlockDataGramian_eq_blockDataGramian]

/-- Symmetry of `discreteBlockDataGramian` whenever every discrete sample `F k` is symmetric. -/
theorem isSymm_discreteBlockDataGramian {K : Type*} {F : ℕ → Matrix K K ℝ}
    (hF : ∀ k, (F k).IsSymm) (n_t : ℕ) : (discreteBlockDataGramian F n_t).IsSymm := by
  ext p q; simp only [Matrix.transpose_apply, discreteBlockDataGramian_apply]
  rw [← Int.natAbs_neg ((q.1 : ℤ) - (p.1 : ℤ)), neg_sub, add_comm (q.1 : ℕ) (p.1 : ℕ),
    (hF _).apply p.2 q.2, (hF _).apply p.2 q.2]
theorem isSymm_discreteTimeMajorGramian {n_b : ℕ} {F : ℕ → Matrix (Fin n_b) (Fin n_b) ℝ}
    (hF : ∀ k, (F k).IsSymm) (n_t : ℕ) : (discreteTimeMajorGramian F n_t).IsSymm := by
  rw [discreteTimeMajorGramian_def, Matrix.reindex_apply]
  exact (isSymm_discreteBlockDataGramian hF n_t).submatrix _
theorem isHermitian_discreteTimeMajorGramian_symmetrizeResponse {n_b : ℕ}
    (F : ℕ → Matrix (Fin n_b) (Fin n_b) ℝ) (n_t : ℕ) :
    (discreteTimeMajorGramian (fun k ↦ symmetrizeResponse (F k)) n_t).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr
    (isSymm_discreteTimeMajorGramian (fun k ↦ isSymm_symmetrizeResponse (F k)) n_t)

/-- Concrete Hilbert-space wavefield witness showing that even when the noiseless collocated
continuum Gramian from `responseMatrix` is strictly positive definite, the discrete Gramian
assembled from `noisyResponse` at `δ > 0` can be symmetric indefinite. -/
theorem exists_noisy_gramian_not_posSemidef :
    ∃ (b : HilbertBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)))
      (ev : Fin 2 → ℝ) (g : Fin 1 → EuclideanSpace ℝ (Fin 2)) (τ δ : ℝ)
      (η : ℕ → Matrix (Fin 1) (Fin 1) ℝ),
      (∀ k, 0 ≤ ev k) ∧ 0 < τ ∧ 0 < δ ∧ (∀ j, (η j).IsSymm) ∧
      (timeMajorBlockGramian (responseMatrix b ev g g) τ 2).PosDef ∧
      (discreteTimeMajorGramian
        (noisyResponse 2 (fun k ↦ responseMatrix b ev g g ((k : ℝ) * τ)) δ η) 2).IsHermitian ∧
      ¬ (discreteTimeMajorGramian
        (noisyResponse 2 (fun k ↦ responseMatrix b ev g g ((k : ℝ) * τ)) δ η) 2).PosSemidef ∧
      ¬ (-discreteTimeMajorGramian
        (noisyResponse 2 (fun k ↦ responseMatrix b ev g g ((k : ℝ) * τ)) δ η) 2).PosSemidef := by
  let b : HilbertBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
    (EuclideanSpace.basisFun (Fin 2) ℝ).toHilbertBasis
  let ev : Fin 2 → ℝ := ![0, (Real.pi / 2) ^ 2]
  let g : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![1, 1]
  let F_ex : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun k ↦ responseMatrix b ev g g ((k : ℝ) * 1)
  let η : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun k ↦ if k = 2 then Matrix.of (fun _ _ ↦ -3) else 0
  have hev : ∀ k, 0 ≤ ev k := fun k ↦ by fin_cases k <;> simp [ev, sq_nonneg]
  have hη_symm : ∀ j, (η j).IsSymm := fun _ ↦ by ext ℓ m; fin_cases ℓ; fin_cases m; rfl
  have hb_repr : ∀ (v : EuclideanSpace ℝ (Fin 2)) (k : Fin 2), b.repr v k = v.ofLp k := fun v k ↦ by
    rw [b.repr_apply_apply, show b k = EuclideanSpace.basisFun (Fin 2) ℝ k from
      congr_fun (OrthonormalBasis.coe_toHilbertBasis _) k, PiLp.inner_apply,
      EuclideanSpace.basisFun_apply]; simp
  have hF_apply : ∀ (t : ℝ) (ℓ m : Fin 1),
      responseMatrix b ev g g t ℓ m = 1 + Real.cos (t * (Real.pi / 2)) := fun t ℓ m ↦ by
    have hsum := ((b.hasSum_inner_mul_inner (g ℓ) (waveField b ev (g m) t)).congr_fun fun k ↦ by
      rw [real_inner_comm (b k), ← b.repr_apply_apply, ← b.repr_apply_apply]).unique
      (hasSum_fintype _)
    rw [responseMatrix_apply, hsum, Fin.sum_univ_two, repr_waveField, repr_waveField, hb_repr,
      hb_repr, show Real.sqrt (ev 1) = Real.pi / 2 from Real.sqrt_sq (by positivity)]; simp [g, ev]
  have hF0 : F_ex 0 0 0 = 2 := by
    change responseMatrix b ev g g (((0 : ℕ) : ℝ) * 1) 0 0 = 2; rw [hF_apply]; norm_num
  have hF1 : F_ex 1 0 0 = 1 := by
    change responseMatrix b ev g g (((1 : ℕ) : ℝ) * 1) 0 0 = 1
    rw [hF_apply]; norm_num [Real.cos_pi_div_two]
  have hF2 : F_ex 2 0 0 = 0 := by
    change responseMatrix b ev g g (((2 : ℕ) : ℝ) * 1) 0 0 = 0
    rw [hF_apply, show (((2 : ℕ) : ℝ) * 1) * (Real.pi / 2) = Real.pi by push_cast; ring,
      Real.cos_pi]; norm_num
  let i₀ : Fin (2 * 1) := ⟨0, by decide⟩
  let i₁ : Fin (2 * 1) := ⟨1, by decide⟩
  have htm0 : (timeMajorEquiv 2 1).symm i₀ = (0, 0) := by rw [timeMajorEquiv_symm_apply]; decide
  have htm1 : (timeMajorEquiv 2 1).symm i₁ = (1, 0) := by rw [timeMajorEquiv_symm_apply]; decide
  let M₀ := discreteTimeMajorGramian F_ex 2
  have huniv : (Finset.univ : Finset (Fin (2 * 1))) = {i₀, i₁} := by decide
  have hM₀_pd : (timeMajorBlockGramian (responseMatrix b ev g g) 1 2).PosDef := by
    rw [← discreteTimeMajorGramian_eq_timeMajorBlockGramian]
    refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr
      (isSymm_discreteTimeMajorGramian (fun _ ↦ isSymm_responseMatrix b ev g _) 2)) fun x hx ↦ ?_
    have hexp : star x ⬝ᵥ (M₀ *ᵥ x) = (x i₀) ^ 2 + (x i₀ + x i₁) ^ 2 := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, huniv,
        Finset.sum_pair (by decide : i₀ ≠ i₁), M₀, discreteTimeMajorGramian_apply, htm0, htm1,
        discreteBlockDataGramian_apply]; norm_num [hF0, hF1, hF2]; ring
    rw [hexp]; by_contra hle
    have h0 : x i₀ = 0 := by nlinarith [sq_nonneg (x i₀), sq_nonneg (x i₀ + x i₁)]
    have h1 : x i₁ = 0 := by nlinarith [sq_nonneg (x i₀ + x i₁)]
    exact hx (funext fun i ↦ by
      rcases Finset.mem_insert.mp (huniv ▸ Finset.mem_univ i) with rfl | hi
      · exact h0
      · exact (Finset.mem_singleton.mp hi) ▸ h1)
  have hrms_gt : 1 < rmsResponseAmplitude 2 F_ex := by
    rw [rmsResponseAmplitude_def, Finset.sum_range_succ, Finset.sum_range_one,
      Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_one, hF0, hF1]
    have hval : (1 / (((1 : ℕ) : ℝ) ^ 2 * ((2 : ℕ) : ℝ))) * ((2 : ℝ) ^ 2 + (1 : ℝ) ^ 2) = 5 / 2 :=
      by norm_num
    rw [hval]; nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 / 2 by norm_num), Real.sqrt_nonneg (5 / 2)]
  let M_δ := discreteTimeMajorGramian (noisyResponse 2 F_ex 1 η) 2
  have hMδ_herm : M_δ.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr
    (isSymm_discreteTimeMajorGramian (fun _ ↦ by ext ℓ m; fin_cases ℓ; fin_cases m; rfl) 2)
  have hMδ00 : M_δ i₀ i₀ = 2 := by
    change discreteTimeMajorGramian (noisyResponse 2 F_ex 1 η) 2 i₀ i₀ = 2
    rw [discreteTimeMajorGramian_apply, htm0, discreteBlockDataGramian_apply, noisyResponse_apply]
    norm_num [η, hF0]
  have hMδ11 : M_δ i₁ i₁ < 0 := by
    have hval : M_δ i₁ i₁ = 1 - (3 / 2 : ℝ) * rmsResponseAmplitude 2 F_ex := by
      change discreteTimeMajorGramian (noisyResponse 2 F_ex 1 η) 2 i₁ i₁ = _
      rw [discreteTimeMajorGramian_apply, htm1, discreteBlockDataGramian_apply, noisyResponse_apply,
        noisyResponse_apply]; norm_num [η, hF0, hF2]; ring
    linarith
  exact ⟨b, ev, g, 1, 1, η, hev, zero_lt_one, zero_lt_one, hη_symm, hM₀_pd, hMδ_herm,
    fun hpsd ↦ by linarith [hpsd.diag_nonneg (i := i₁)],
    fun hpsd ↦ by have h : 0 ≤ -M_δ i₀ i₀ := hpsd.diag_nonneg (i := i₀); linarith⟩

end NoisyResponseAndGramian

/-! ### Diagonal-Shift Regularization -/

section DiagonalShift

section ShiftOp
variable {ι : Type*} [DecidableEq ι]
/-- Diagonal-shift (Tikhonov-type) regularization $M_\alpha = M + \alpha I$. -/
def diagonalShiftReg (M : Matrix ι ι ℝ) (α : ℝ) : Matrix ι ι ℝ := M + α • 1
theorem diagonalShiftReg_def (M : Matrix ι ι ℝ) (α : ℝ) :
    diagonalShiftReg M α = M + α • 1 := by rfl
@[simp, grind =] theorem diagonalShiftReg_zero (M : Matrix ι ι ℝ) :
    diagonalShiftReg M 0 = M := by simp [diagonalShiftReg_def]
@[simp, grind =] theorem diagonalShiftReg_apply (M : Matrix ι ι ℝ) (α : ℝ) (i j : ι) :
    diagonalShiftReg M α i j = M i j + α * (1 : Matrix ι ι ℝ) i j := by rfl
theorem isSymm_diagonalShiftReg {M : Matrix ι ι ℝ} (hM : M.IsSymm) (α : ℝ) :
    (diagonalShiftReg M α).IsSymm := hM.add (Matrix.isSymm_one.smul α)
theorem isHermitian_diagonalShiftReg {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (α : ℝ) :
    (diagonalShiftReg M α).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr
    (isSymm_diagonalShiftReg (Matrix.isHermitian_iff_isSymm.mp hM) α)
end ShiftOp

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Minimal positive-definiteness shift threshold $\max\{0, -\lambda_{\min}(M)\} + \epsilon$. -/
noncomputable def minDiagonalShift [Nonempty ι] {M : Matrix ι ι ℝ} (hM : M.IsHermitian)
    (ε : ℝ) : ℝ := max 0 (-hM.minEigenvalue) + ε
theorem minDiagonalShift_def [Nonempty ι] {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (ε : ℝ) :
    minDiagonalShift hM ε = max 0 (-hM.minEigenvalue) + ε := by rfl
/-- Uniform spectral shift action on eigenvectors of `M`. -/
theorem toEuclideanLin_diagonalShiftReg_of_apply_eq_smul {M : Matrix ι ι ℝ} (α : ℝ) {μ : ℝ}
    {v : EuclideanSpace ℝ ι} (hv : Matrix.toEuclideanLin M v = μ • v) :
    Matrix.toEuclideanLin (diagonalShiftReg M α) v = (μ + α) • v := by
  rw [diagonalShiftReg_def, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hv]
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply, add_smul]

/-- Exact characterization of strict positive definiteness for diagonal-shift regularization. -/
theorem posDef_diagonalShiftReg_iff [Nonempty ι] {M : Matrix ι ι ℝ} (hM : M.IsHermitian)
    (α : ℝ) : (diagonalShiftReg M α).PosDef ↔ -hM.minEigenvalue < α := by
  refine ⟨fun hpd ↦ ?_, fun hα ↦ ?_⟩
  · obtain ⟨i₀, hi₀⟩ := hM.isLeast_range_eigenvalues_minEigenvalue.1
    let u : EuclideanSpace ℝ ι := hM.eigenvectorBasis i₀
    have hu_norm : ‖u‖ = 1 := hM.eigenvectorBasis.orthonormal.1 i₀
    have hu_ne : u.ofLp ≠ 0 := fun h0 ↦ by
      have hu0 : u = 0 := WithLp.ofLp_injective 2 h0
      rw [hu0, norm_zero] at hu_norm; norm_num at hu_norm
    have hmul : diagonalShiftReg M α *ᵥ u.ofLp = (hM.minEigenvalue + α) • u.ofLp := by
      rw [diagonalShiftReg_def, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        hM.mulVec_eigenvectorBasis i₀, hi₀, add_smul]
    have hpos := hpd.dotProduct_mulVec_pos hu_ne
    have hdot : star u.ofLp ⬝ᵥ u.ofLp = 1 := by
      have h1 : ⟪u, u⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hu_norm, one_pow]
      rw [PiLp.inner_apply] at h1
      simpa only [RCLike.inner_apply, RCLike.conj_to_real, star_trivial, dotProduct] using h1
    rw [hmul, dotProduct_smul, smul_eq_mul, hdot, mul_one] at hpos; linarith
  · refine Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_diagonalShiftReg hM α) fun x hx ↦ ?_
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hx
    have hxx_pos : 0 < x ⬝ᵥ x := Finset.sum_pos' (fun i _ ↦ mul_self_nonneg (x i))
      ⟨k, Finset.mem_univ k, mul_self_pos.mpr hk⟩
    rw [star_trivial, diagonalShiftReg_def, Matrix.add_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
    linarith [hM.minEigenvalue_mul_dotProduct_le x,
      mul_pos (by linarith : 0 < hM.minEigenvalue + α) hxx_pos]

/-- Whenever `0 < ε` and `minDiagonalShift hM ε ≤ α`, `diagonalShiftReg M α` is `PosDef`. -/
theorem posDef_diagonalShiftReg [Nonempty ι] {M : Matrix ι ι ℝ} (hM : M.IsHermitian) {α ε : ℝ}
    (hε : 0 < ε) (hα : minDiagonalShift hM ε ≤ α) : (diagonalShiftReg M α).PosDef := by
  rw [posDef_diagonalShiftReg_iff hM]; rw [minDiagonalShift_def] at hα
  linarith [le_max_right 0 (-hM.minEigenvalue)]

end DiagonalShift

/-! ### Eigenvalue-Floor Regularization and Higham PSD Projection Bridge -/

private lemma vecMul_eigenvectorUnitary_injective {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) :
    Function.Injective (hM.eigenvectorUnitary : Matrix ι ι ℝ).vecMul := fun x y hxy ↦ by
  have hmul : (hM.eigenvectorUnitary : Matrix ι ι ℝ) *
      (hM.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ = 1 := by
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self hM.eigenvectorUnitary
  simpa [Matrix.vecMul_vecMul, hmul] using
    congr_arg (fun z ↦ (hM.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ.vecMul z) hxy

section EigenvalueFloor
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- Eigenvalue-floor threshold
$\lambda_{\mathrm{floor}} = \max\{\rho \lambda_{\max}(M), \epsilon\}$. -/
noncomputable def eigenvalueFloorThreshold {M : Matrix ι ι ℝ} (hM : M.IsHermitian)
    (ρ ε : ℝ) : ℝ := max (ρ * hM.maxEigenvalue) ε
theorem eigenvalueFloorThreshold_def {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (ρ ε : ℝ) :
    eigenvalueFloorThreshold hM ρ ε = max (ρ * hM.maxEigenvalue) ε := by rfl
/-- Strict positivity of `eigenvalueFloorThreshold` whenever `0 < ε`, even when `λ_max ≤ 0`. -/
theorem eigenvalueFloorThreshold_pos {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (ρ : ℝ) {ε : ℝ}
    (hε : 0 < ε) : 0 < eigenvalueFloorThreshold hM ρ ε := hε.trans_le (le_max_right _ _)
theorem eigenvalueFloorThreshold_eq_of_maxEigenvalue_nonpos {M : Matrix ι ι ℝ}
    (hM : M.IsHermitian) {ρ ε : ℝ} (hρ : 0 ≤ ρ) (hε : 0 ≤ ε) (hmax : hM.maxEigenvalue ≤ 0) :
    eigenvalueFloorThreshold hM ρ ε = ε :=
  max_eq_right ((mul_nonpos_of_nonneg_of_nonpos hρ hmax).trans hε)

/-- Spectral eigenvalue-floor regularization replacing every eigenvalue $\Lambda_i$ of `M` by
$\max\{\Lambda_i, \lambda_{\mathrm{floor}}(M, \rho, \epsilon)\}$ via the Hermitian CFC. -/
noncomputable def eigenvalueFloorReg {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (ρ ε : ℝ) :
    Matrix ι ι ℝ := hM.cfc (fun t : ℝ ↦ max t (eigenvalueFloorThreshold hM ρ ε))
theorem eigenvalueFloorReg_def {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (ρ ε : ℝ) :
    eigenvalueFloorReg hM ρ ε = hM.cfc (fun t : ℝ ↦ max t (eigenvalueFloorThreshold hM ρ ε)) := by
  rfl
theorem eigenvalueFloorReg_eq_cfc {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (ρ ε : ℝ) :
    eigenvalueFloorReg hM ρ ε = cfc (fun t : ℝ ↦ max t (eigenvalueFloorThreshold hM ρ ε)) M :=
  (hM.cfc_eq _).symm

/-- Spectral diagonalization $M_{\rho, \epsilon} = V \, \mathrm{diag}(\max\{\Lambda_i,
\lambda_{\mathrm{floor}}\}) \, V^\top$ in the eigenvector basis `V = hM.eigenvectorUnitary`. -/
theorem eigenvalueFloorReg_eq_eigenvectorUnitary {M : Matrix ι ι ℝ} (hM : M.IsHermitian)
    (ρ ε : ℝ) : eigenvalueFloorReg hM ρ ε = (hM.eigenvectorUnitary : Matrix ι ι ℝ) *
      Matrix.diagonal (fun i ↦ max (hM.eigenvalues i) (eigenvalueFloorThreshold hM ρ ε)) *
      (hM.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ := by
  change Unitary.conjStarAlgAut ℝ (Matrix ι ι ℝ) hM.eigenvectorUnitary
      (Matrix.diagonal (RCLike.ofReal ∘ (fun t : ℝ ↦ max t (eigenvalueFloorThreshold hM ρ ε)) ∘
        hM.eigenvalues)) = _
  rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial]; rfl

theorem isSymm_eigenvalueFloorReg {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (ρ ε : ℝ) :
    (eigenvalueFloorReg hM ρ ε).IsSymm := by
  rw [eigenvalueFloorReg_eq_eigenvectorUnitary, Matrix.IsSymm, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose, Matrix.mul_assoc]
theorem isHermitian_eigenvalueFloorReg {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (ρ ε : ℝ) :
    (eigenvalueFloorReg hM ρ ε).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_eigenvalueFloorReg hM ρ ε)
/-- For every `ρ : ℝ` and `0 < ε`, `eigenvalueFloorReg hM ρ ε` is strictly positive definite. -/
theorem posDef_eigenvalueFloorReg {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (ρ : ℝ) {ε : ℝ}
    (hε : 0 < ε) : (eigenvalueFloorReg hM ρ ε).PosDef := by
  rw [eigenvalueFloorReg_eq_eigenvectorUnitary, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact (Matrix.PosDef.diagonal fun _ ↦
    (eigenvalueFloorThreshold_pos hM ρ hε).trans_le (le_max_right _ _)).mul_mul_conjTranspose_same
    (vecMul_eigenvectorUnitary_injective hM)

/-- Action of `eigenvalueFloorReg` on any eigenvector `v` of `M` with eigenvalue `μ`. -/
theorem toEuclideanLin_eigenvalueFloorReg_of_apply_eq_smul {M : Matrix ι ι ℝ}
    (hM : M.IsHermitian) (ρ ε : ℝ) {μ : ℝ} {v : EuclideanSpace ℝ ι}
    (hv : Matrix.toEuclideanLin M v = μ • v) :
    Matrix.toEuclideanLin (eigenvalueFloorReg hM ρ ε) v =
      max μ (eigenvalueFloorThreshold hM ρ ε) • v := by
  rw [eigenvalueFloorReg_eq_cfc]; exact hM.toEuclideanLin_cfc_apply_of_apply_eq_smul _ hv
/-- Energetic-mode preservation for eigenvectors with `eigenvalueFloorThreshold hM ρ ε ≤ μ`. -/
theorem toEuclideanLin_eigenvalueFloorReg_eq_of_threshold_le {M : Matrix ι ι ℝ}
    (hM : M.IsHermitian) {ρ ε μ : ℝ} {v : EuclideanSpace ℝ ι}
    (hv : Matrix.toEuclideanLin M v = μ • v) (hμ : eigenvalueFloorThreshold hM ρ ε ≤ μ) :
    Matrix.toEuclideanLin (eigenvalueFloorReg hM ρ ε) v = μ • v ∧
      Matrix.toEuclideanLin (eigenvalueFloorReg hM ρ ε) v = Matrix.toEuclideanLin M v := by
  have hact := toEuclideanLin_eigenvalueFloorReg_of_apply_eq_smul hM ρ ε hv
  rw [max_eq_left hμ] at hact; exact ⟨hact, hact.trans hv.symm⟩
/-- When `eigenvalueFloorThreshold hM ρ ε ≤ hM.minEigenvalue`, `eigenvalueFloorReg hM ρ ε = M`. -/
theorem eigenvalueFloorReg_eq_self_of_threshold_le_minEigenvalue {M : Matrix ι ι ℝ}
    (hM : M.IsHermitian) {ρ ε : ℝ} (hle : eigenvalueFloorThreshold hM ρ ε ≤ hM.minEigenvalue) :
    eigenvalueFloorReg hM ρ ε = M := by
  have hdiag : (fun i ↦ max (hM.eigenvalues i) (eigenvalueFloorThreshold hM ρ ε)) =
      hM.eigenvalues := funext fun i ↦ max_eq_left (hle.trans (hM.minEigenvalue_le_eigenvalues i))
  have hid : Unitary.conjStarAlgAut ℝ (Matrix ι ι ℝ) hM.eigenvectorUnitary
      (Matrix.diagonal (RCLike.ofReal ∘ (fun t : ℝ ↦ t) ∘ hM.eigenvalues)) = M := by
    change hM.cfc (fun t : ℝ ↦ t) = M; rw [← hM.cfc_eq, cfc_id' ℝ M hM.isSelfAdjoint]
  rw [eigenvalueFloorReg_eq_eigenvectorUnitary, hdiag]
  rwa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial] at hid

/-- Spectral condition-number cap: when `0 < ρ ≤ 1`, `0 < ε`, and `ε ≤ ρ * hM.maxEigenvalue`,
`eigenvalueFloorReg hM ρ ε` has Euclidean condition number at most `1 / ρ`. -/
theorem l2CondNumber_eigenvalueFloorReg_le {M : Matrix ι ι ℝ} (hM : M.IsHermitian) {ρ ε : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hε : 0 < ε) (hε_le : ε ≤ ρ * hM.maxEigenvalue) :
    (eigenvalueFloorReg hM ρ ε).l2CondNumber ≤ 1 / ρ := by
  open scoped Matrix.Norms.L2Operator in
  have hmax_pos : 0 < hM.maxEigenvalue := pos_of_mul_pos_right (hε.trans_le hε_le) hρ.le
  set τ_f := eigenvalueFloorThreshold hM ρ ε
  have hτ_eq : τ_f = ρ * hM.maxEigenvalue := max_eq_left hε_le
  have hτ_pos : 0 < τ_f := eigenvalueFloorThreshold_pos hM ρ hε
  let d : ι → ℝ := fun i ↦ max (hM.eigenvalues i) τ_f
  have hUT : (hM.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ ∈ Matrix.unitaryGroup ι ℝ := by
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.star_mem hM.eigenvectorUnitary.prop
  rw [eigenvalueFloorReg_eq_eigenvectorUnitary,
    Matrix.l2CondNumber_unitary_mul_mul (Matrix.diagonal d) hM.eigenvectorUnitary.prop hUT,
    Matrix.l2CondNumber_def]
  have hd_pos : ∀ i, 0 < d i := fun _ ↦ hτ_pos.trans_le (le_max_right _ _)
  have hd_inv : (Matrix.diagonal d)⁻¹ = Matrix.diagonal (fun i ↦ (d i)⁻¹) :=
    Matrix.inv_eq_right_inv (by
      rw [Matrix.diagonal_mul_diagonal,
        show (fun i ↦ d i * (d i)⁻¹) = fun _ ↦ 1 from funext fun i ↦ mul_inv_cancel₀ (hd_pos i).ne',
        Matrix.diagonal_one])
  have hnorm_d : ‖Matrix.diagonal d‖ ≤ hM.maxEigenvalue := by
    rw [Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg hmax_pos.le]; intro i
    rw [Real.norm_eq_abs, abs_of_pos (hd_pos i)]
    exact max_le (hM.eigenvalues_le_maxEigenvalue i) (hτ_eq.trans_le (by nlinarith))
  have hnorm_inv : ‖(Matrix.diagonal d)⁻¹‖ ≤ τ_f⁻¹ := by
    rw [hd_inv, Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg (inv_nonneg.mpr hτ_pos.le)]
    intro i; rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hd_pos i))]
    exact inv_anti₀ hτ_pos (le_max_right _ _)
  refine (mul_le_mul hnorm_d hnorm_inv (norm_nonneg _) hmax_pos.le).trans ?_
  rw [hτ_eq, ← div_eq_mul_inv]
  exact (show hM.maxEigenvalue / (ρ * hM.maxEigenvalue) = 1 / ρ by
    field_simp [hρ.ne', hmax_pos.ne']).le

private lemma eigenvalueFloorReg_sub_posSemidefPart_eq {M : Matrix ι ι ℝ} (hM : M.IsHermitian)
    (ρ ε : ℝ) : eigenvalueFloorReg hM ρ ε - hM.posSemidefPart =
      (hM.eigenvectorUnitary : Matrix ι ι ℝ) * Matrix.diagonal (fun i ↦
        max (hM.eigenvalues i) (eigenvalueFloorThreshold hM ρ ε) - max (hM.eigenvalues i) 0) *
      (hM.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ := by
  have hpos : hM.posSemidefPart = (hM.eigenvectorUnitary : Matrix ι ι ℝ) *
      Matrix.diagonal (fun i ↦ max (hM.eigenvalues i) 0) *
      (hM.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ := by
    rw [hM.posSemidefPart_eq_conjStarAlgAut, Unitary.conjStarAlgAut_apply,
      Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]; rfl
  rw [eigenvalueFloorReg_eq_eigenvectorUnitary, hpos, ← Matrix.sub_mul, ← Matrix.mul_sub,
    Matrix.diagonal_sub]

private lemma sub_max_zero_bounds {c : ℝ} (hc : 0 ≤ c) (t : ℝ) :
    0 ≤ max t c - max t 0 ∧ max t c - max t 0 ≤ c := by
  refine ⟨sub_nonneg.mpr (max_le_max_left t hc), ?_⟩
  rcases le_total t 0 with ht | ht
  · rw [max_eq_right ht, sub_zero, max_eq_right (ht.trans hc)]
  · rw [max_eq_left ht]
    exact sub_le_iff_le_add.mpr (max_le (le_add_of_nonneg_left hc) (le_add_of_nonneg_right ht))

/-- Loewner dominance over Higham's nearest positive semidefinite matrix `hM.posSemidefPart`. -/
theorem posSemidef_eigenvalueFloorReg_sub_posSemidefPart {M : Matrix ι ι ℝ} (hM : M.IsHermitian)
    {ρ ε : ℝ} (hfloor : 0 ≤ eigenvalueFloorThreshold hM ρ ε) :
    (eigenvalueFloorReg hM ρ ε - hM.posSemidefPart).PosSemidef := by
  rw [eigenvalueFloorReg_sub_posSemidefPart_eq, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact (Matrix.PosSemidef.diagonal fun _ ↦
    (sub_max_zero_bounds hfloor _).1).mul_mul_conjTranspose_same _

/-- Euclidean operator-norm distance bound from `eigenvalueFloorReg` to `hM.posSemidefPart`. -/
theorem opNorm_toEuclideanCLM_eigenvalueFloorReg_sub_posSemidefPart_le {M : Matrix ι ι ℝ}
    (hM : M.IsHermitian) {ρ ε : ℝ} (hfloor : 0 ≤ eigenvalueFloorThreshold hM ρ ε) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι) (eigenvalueFloorReg hM ρ ε - hM.posSemidefPart)‖ ≤
      eigenvalueFloorThreshold hM ρ ε := by
  open scoped Matrix.Norms.L2Operator in
  rw [← Matrix.cstar_norm_def, eigenvalueFloorReg_sub_posSemidefPart_eq]
  have hUT : ((hM.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ : Matrix ι ι ℝ) =
      ((star hM.eigenvectorUnitary : unitary (Matrix ι ι ℝ)) : Matrix ι ι ℝ) := by
    simp [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [hUT, CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul,
    Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg hfloor]; intro i
  obtain ⟨h0, hle⟩ := sub_max_zero_bounds hfloor (hM.eigenvalues i)
  rwa [Real.norm_eq_abs, abs_of_nonneg h0]

open scoped Matrix.Norms.Frobenius in
/-- Frobenius-norm distance bound from `eigenvalueFloorReg` to `hM.posSemidefPart`. -/
theorem frobenius_norm_eigenvalueFloorReg_sub_posSemidefPart_le {M : Matrix ι ι ℝ}
    (hM : M.IsHermitian) {ρ ε : ℝ} (hfloor : 0 ≤ eigenvalueFloorThreshold hM ρ ε) :
    ‖eigenvalueFloorReg hM ρ ε - hM.posSemidefPart‖ ≤
      Real.sqrt (Fintype.card ι) * eigenvalueFloorThreshold hM ρ ε := by
  let d : ι → ℝ := fun i ↦
    max (hM.eigenvalues i) (eigenvalueFloorThreshold hM ρ ε) - max (hM.eigenvalues i) 0
  let U : Matrix ι ι ℝ := hM.eigenvectorUnitary
  have hUTU : Uᵀ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hM.eigenvectorUnitary
  have hsq_eq : ‖eigenvalueFloorReg hM ρ ε - hM.posSemidefPart‖ ^ 2 = ∑ i : ι, (d i) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial, eigenvalueFloorReg_sub_posSemidefPart_eq]
    change ((U * Matrix.diagonal d * Uᵀ)ᵀ * (U * Matrix.diagonal d * Uᵀ)).trace = _
    have hprod : (U * Matrix.diagonal d * Uᵀ)ᵀ * (U * Matrix.diagonal d * Uᵀ) =
        U * (Matrix.diagonal d * Matrix.diagonal d) * Uᵀ := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.diagonal_transpose]
      calc U * (Matrix.diagonal d * Uᵀ) * (U * Matrix.diagonal d * Uᵀ)
          = U * Matrix.diagonal d * (Uᵀ * U) * Matrix.diagonal d * Uᵀ := by
            simp only [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal d * Matrix.diagonal d) * Uᵀ := by
            rw [hUTU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [hprod, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUTU, Matrix.one_mul,
      Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
    exact Finset.sum_congr rfl fun i _ ↦ (sq (d i)).symm
  refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) hfloor)
  rw [hsq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  exact (Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀
    (sub_max_zero_bounds hfloor (hM.eigenvalues i)).1
    (sub_max_zero_bounds hfloor (hM.eigenvalues i)).2 2).trans_eq (by simp [nsmul_eq_mul])

/-- Convergence of `eigenvalueFloorReg` to `hM.posSemidefPart` as `ρ → 0` and `ε → 0`. -/
theorem tendsto_eigenvalueFloorReg_posSemidefPart {α : Type*} {l : Filter α}
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) {ρ ε : α → ℝ}
    (hρ : Filter.Tendsto ρ l (nhds 0)) (hε : Filter.Tendsto ε l (nhds 0)) :
    Filter.Tendsto (fun a ↦ eigenvalueFloorReg hM (ρ a) (ε a)) l (nhds hM.posSemidefPart) := by
  have hthresh : Filter.Tendsto (fun a ↦ eigenvalueFloorThreshold hM (ρ a) (ε a)) l (nhds 0) := by
    have hmul : Filter.Tendsto (fun a ↦ ρ a * hM.maxEigenvalue) l (nhds 0) := by
      simpa using hρ.mul_const hM.maxEigenvalue
    simpa [eigenvalueFloorThreshold_def] using hmul.max hε
  rw [show (fun a ↦ eigenvalueFloorReg hM (ρ a) (ε a)) =
      fun a ↦ cfc (fun t : ℝ ↦ max t (eigenvalueFloorThreshold hM (ρ a) (ε a))) M from
      funext fun a ↦ eigenvalueFloorReg_eq_cfc hM (ρ a) (ε a), hM.posSemidefPart_eq_cfc]
  exact TauCeti.tendsto_matrix_cfc_fun (fun _ ↦ tendsto_const_nhds.max hthresh) M

end EigenvalueFloor

/-! ### Regularized Reconstructions and Quadrature-Weighted Error Metrics -/

private lemma massMatrix_dataGeneratedSolutions_eq {ι P : Type*} [Fintype ι] [LinearOrder ι]
    [Fintype P] [DecidableEq P] (W : P → ℝ) (U₀ : Matrix ι P ℝ) {M_reg : Matrix ι ι ℝ}
    (hM_reg : M_reg.PosDef) (hM₀ : (massMatrix W U₀).PosDef) :
    massMatrix W (dataGeneratedSolutions U₀ hM_reg hM₀) = M_reg := by
  rw [dataGeneratedSolutions_def, massMatrix_mul_left, Matrix.transpose_mul]
  calc choleskyFactor hM_reg * (choleskyFactor hM₀)⁻¹ * massMatrix W U₀ *
        (((choleskyFactor hM₀)⁻¹)ᵀ * (choleskyFactor hM_reg)ᵀ)
      = choleskyFactor hM_reg *
          ((choleskyFactor hM₀)⁻¹ * massMatrix W U₀ * ((choleskyFactor hM₀)⁻¹)ᵀ) *
          (choleskyFactor hM_reg)ᵀ := by simp only [Matrix.mul_assoc]
    _ = M_reg := by
        rw [inv_choleskyFactor_mul_self_mul_inv_transpose, Matrix.mul_one,
          choleskyFactor_mul_transpose]

section RegularizedSolutions
variable {ι P : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι]

/-- Diagonal-shift regularized internal solutions $\mathbf{U}_\alpha = L_\alpha L_0^{-1} U_0$. -/
noncomputable def diagShiftSolutions (U₀ : Matrix ι P ℝ) {M M₀ : Matrix ι ι ℝ}
    (hM : M.IsHermitian) {α ε : ℝ} (hε : 0 < ε) (hα : minDiagonalShift hM ε ≤ α)
    (hM₀ : M₀.PosDef) : Matrix ι P ℝ :=
  dataGeneratedSolutions U₀ (posDef_diagonalShiftReg hM hε hα) hM₀
theorem diagShiftSolutions_def (U₀ : Matrix ι P ℝ) {M M₀ : Matrix ι ι ℝ}
    (hM : M.IsHermitian) {α ε : ℝ} (hε : 0 < ε) (hα : minDiagonalShift hM ε ≤ α)
    (hM₀ : M₀.PosDef) : diagShiftSolutions U₀ hM hε hα hM₀ =
      dataGeneratedSolutions U₀ (posDef_diagonalShiftReg hM hε hα) hM₀ := by rfl
theorem isAdmissible_diagShiftSolutions (U₀ : Matrix ι P ℝ) {M M₀ : Matrix ι ι ℝ}
    (hM : M.IsHermitian) {α ε : ℝ} (hε : 0 < ε) (hα : minDiagonalShift hM ε ≤ α)
    (hM₀ : M₀.PosDef) : IsAdmissible U₀ (diagShiftSolutions U₀ hM hε hα hM₀) :=
  isAdmissible_dataGeneratedSolutions U₀ (posDef_diagonalShiftReg hM hε hα) hM₀
theorem massMatrix_diagShiftSolutions [Fintype P] [DecidableEq P] (W : P → ℝ)
    (U₀ : Matrix ι P ℝ) {M : Matrix ι ι ℝ} (hM : M.IsHermitian) {α ε : ℝ} (hε : 0 < ε)
    (hα : minDiagonalShift hM ε ≤ α) (hM₀ : (massMatrix W U₀).PosDef) :
    massMatrix W (diagShiftSolutions U₀ hM hε hα hM₀) = diagonalShiftReg M α :=
  massMatrix_dataGeneratedSolutions_eq W U₀ _ hM₀

/-- Eigenvalue-floor regularized internal solutions
$\mathbf{U}_{\rho,\epsilon} = L_{\rho,\epsilon} L_0^{-1} U_0$. -/
noncomputable def eigenvalueFloorSolutions (U₀ : Matrix ι P ℝ) {M M₀ : Matrix ι ι ℝ}
    (hM : M.IsHermitian) (ρ : ℝ) {ε : ℝ} (hε : 0 < ε) (hM₀ : M₀.PosDef) : Matrix ι P ℝ :=
  dataGeneratedSolutions U₀ (posDef_eigenvalueFloorReg hM ρ hε) hM₀
theorem eigenvalueFloorSolutions_def (U₀ : Matrix ι P ℝ) {M M₀ : Matrix ι ι ℝ}
    (hM : M.IsHermitian) (ρ : ℝ) {ε : ℝ} (hε : 0 < ε) (hM₀ : M₀.PosDef) :
    eigenvalueFloorSolutions U₀ hM ρ hε hM₀ =
      dataGeneratedSolutions U₀ (posDef_eigenvalueFloorReg hM ρ hε) hM₀ := by rfl
theorem isAdmissible_eigenvalueFloorSolutions (U₀ : Matrix ι P ℝ) {M M₀ : Matrix ι ι ℝ}
    (hM : M.IsHermitian) (ρ : ℝ) {ε : ℝ} (hε : 0 < ε) (hM₀ : M₀.PosDef) :
    IsAdmissible U₀ (eigenvalueFloorSolutions U₀ hM ρ hε hM₀) :=
  isAdmissible_dataGeneratedSolutions U₀ (posDef_eigenvalueFloorReg hM ρ hε) hM₀
theorem massMatrix_eigenvalueFloorSolutions [Fintype P] [DecidableEq P] (W : P → ℝ)
    (U₀ : Matrix ι P ℝ) {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (ρ : ℝ) {ε : ℝ} (hε : 0 < ε)
    (hM₀ : (massMatrix W U₀).PosDef) :
    massMatrix W (eigenvalueFloorSolutions U₀ hM ρ hε hM₀) = eigenvalueFloorReg hM ρ ε :=
  massMatrix_dataGeneratedSolutions_eq W U₀ _ hM₀
end RegularizedSolutions

section SnapshotMetric
variable {P : Type*} [Fintype P]
/-- Per-snapshot relative error $E_{\mathrm{rel}} = \|u_{\mathrm{true}} - \mathbf{u}\|_W /
\|u_{\mathrm{true}}\|_W$ in `weightedRowNorm W`. -/
noncomputable def snapshotRelError (W : P → ℝ) (u_true u_rec : P → ℝ) : ℝ :=
  weightedRowNorm W (u_true - u_rec) / weightedRowNorm W u_true
theorem snapshotRelError_def (W : P → ℝ) (u_true u_rec : P → ℝ) :
    snapshotRelError W u_true u_rec =
      weightedRowNorm W (u_true - u_rec) / weightedRowNorm W u_true := by rfl
theorem snapshotRelError_nonneg (W : P → ℝ) (u_true u_rec : P → ℝ) :
    0 ≤ snapshotRelError W u_true u_rec :=
  div_nonneg (weightedRowNorm_nonneg W _) (weightedRowNorm_nonneg W _)
@[simp, grind =] theorem snapshotRelError_self (W : P → ℝ) (u : P → ℝ) :
    snapshotRelError W u u = 0 := by simp [snapshotRelError_def]
/-- For `W > 0` and `u_true ≠ 0`, `snapshotRelError W u_true u_rec = 0 ↔ u_rec = u_true`. -/
theorem snapshotRelError_eq_zero_iff {W : P → ℝ} (hW : ∀ p, 0 < W p) {u_true : P → ℝ}
    (hu : u_true ≠ 0) (u_rec : P → ℝ) : snapshotRelError W u_true u_rec = 0 ↔ u_rec = u_true := by
  rw [snapshotRelError_def, div_eq_zero_iff,
    or_iff_left (mt (weightedRowNorm_eq_zero_iff hW u_true).mp hu),
    weightedRowNorm_eq_zero_iff hW, sub_eq_zero, eq_comm]
end SnapshotMetric

section StackedMetrics
variable {ι P : Type*} [Fintype ι] [Fintype P] [DecidableEq P]
/-- Aggregate relative error $E_{\mathrm{agg}} = \|U - \mathbf{U}\|_2 / \|U\|_2$. -/
noncomputable def aggRelError (W : P → ℝ) (U U_rec : Matrix ι P ℝ) : ℝ :=
  stackedNorm W (U - U_rec) / stackedNorm W U
/-- Data-generated to background error ratio
$E_{\mathrm{DG/BG}} = \|U - \mathbf{U}\|_2 / \|U - U_0\|_2$. -/
noncomputable def dgBgRatio (W : P → ℝ) (U U_rec U₀ : Matrix ι P ℝ) : ℝ :=
  stackedNorm W (U - U_rec) / stackedNorm W (U - U₀)
theorem aggRelError_def (W : P → ℝ) (U U_rec : Matrix ι P ℝ) :
    aggRelError W U U_rec = stackedNorm W (U - U_rec) / stackedNorm W U := by rfl
theorem dgBgRatio_def (W : P → ℝ) (U U_rec U₀ : Matrix ι P ℝ) :
    dgBgRatio W U U_rec U₀ = stackedNorm W (U - U_rec) / stackedNorm W (U - U₀) := by rfl
theorem aggRelError_nonneg (W : P → ℝ) (U U_rec : Matrix ι P ℝ) : 0 ≤ aggRelError W U U_rec :=
  div_nonneg (stackedNorm_nonneg W _) (stackedNorm_nonneg W _)
theorem dgBgRatio_nonneg (W : P → ℝ) (U U_rec U₀ : Matrix ι P ℝ) : 0 ≤ dgBgRatio W U U_rec U₀ :=
  div_nonneg (stackedNorm_nonneg W _) (stackedNorm_nonneg W _)
@[simp, grind =] theorem aggRelError_self (W : P → ℝ) (U : Matrix ι P ℝ) :
    aggRelError W U U = 0 := by simp [aggRelError_def]
@[simp, grind =] theorem dgBgRatio_self_left (W : P → ℝ) (U U₀ : Matrix ι P ℝ) :
    dgBgRatio W U U U₀ = 0 := by simp [dgBgRatio_def]
/-- For `W > 0` and `U ≠ 0`, `aggRelError W U U_rec = 0 ↔ U_rec = U`. -/
theorem aggRelError_eq_zero_iff {W : P → ℝ} (hW : ∀ p, 0 < W p) {U : Matrix ι P ℝ} (hU : U ≠ 0)
    (U_rec : Matrix ι P ℝ) : aggRelError W U U_rec = 0 ↔ U_rec = U := by
  rw [aggRelError_def, div_eq_zero_iff, or_iff_left (mt (stackedNorm_eq_zero_iff hW U).mp hU),
    stackedNorm_eq_zero_iff hW, sub_eq_zero, eq_comm]
/-- For `W > 0` and `U ≠ U₀`, `dgBgRatio W U U_rec U₀ = 0 ↔ U_rec = U`. -/
theorem dgBgRatio_eq_zero_iff {W : P → ℝ} (hW : ∀ p, 0 < W p) {U U₀ : Matrix ι P ℝ}
    (hUU₀ : U ≠ U₀) (U_rec : Matrix ι P ℝ) : dgBgRatio W U U_rec U₀ = 0 ↔ U_rec = U := by
  rw [dgBgRatio_def, div_eq_zero_iff,
    or_iff_left (mt (stackedNorm_eq_zero_iff hW _).mp (sub_ne_zero.mpr hUU₀)),
    stackedNorm_eq_zero_iff hW, sub_eq_zero, eq_comm]
/-- Improvement criterion: for `W > 0` and `U ≠ U₀`, `dgBgRatio W U U_rec U₀ < 1` holds if and only
if `stackedNorm W (U - U_rec) < stackedNorm W (U - U₀)`. -/
theorem dgBgRatio_lt_one_iff {W : P → ℝ} (hW : ∀ p, 0 < W p) {U U_rec U₀ : Matrix ι P ℝ}
    (hUU₀ : U ≠ U₀) :
    dgBgRatio W U U_rec U₀ < 1 ↔ stackedNorm W (U - U_rec) < stackedNorm W (U - U₀) := by
  have hne := mt (stackedNorm_eq_zero_iff hW _).mp (sub_ne_zero.mpr hUU₀)
  rw [dgBgRatio_def, div_lt_one (lt_of_le_of_ne (stackedNorm_nonneg W _) (Ne.symm hne))]
end StackedMetrics

end Papers.arxiv_2608_04989
