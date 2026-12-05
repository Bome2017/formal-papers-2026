module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lionel Tondji, Abakar A. Mahamat, and
   Idriss Tondji, "Accelerated Exact Recovery from Noisy Data via Averaging and Noise-Aware
   Adaptive Bregman-Kaczmarz", arXiv:2607.16003 (v1), https://arxiv.org/abs/2607.16003. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md. -/

public import Papers.arxiv_2607_16003.ConvexBregman
public import Papers.arxiv_2607_16003.SpectralAndWeights

import TauCeti.Probability.Independence.CondExp

/-!
# Stochastic Process, Matrix-Vector Form, and Expected One-Step Descent (`arXiv:2607.16003`)

Formalization of the Adaptive Averaged Bregman-Kaczmarz (AABK) update direction, primal-dual
iterates, matrix-vector representation, i.i.d. batch moment identities, conditional noise-variance
identities, independent-noise filtration model, and expected one-step Bregman descent bound from
Lionel Tondji, Abakar A. Mahamat, and Idriss Tondji, *Accelerated Exact Recovery from Noisy Data via
Averaging and Noise-Aware Adaptive Bregman-Kaczmarz* (`arXiv:2607.16003v1`), Sections 2.1, 4.2,
4.6, and Appendix B.

## Main declarations

- **Direction splitting & iterates**: `Papers.arxiv_2607_16003.aabkStepDir`, `aabkStepDir_def`,
  `aabkNoiselessDir`, `aabkNoiselessDir_def`, `aabkNoiseDir`, `aabkNoiseDir_def`,
  `aabkNoiseDir_zero`, `aabkStepDir_eq_sub`, `aabkStepDir_zero_eps`, `rowVec_mem_range_transpose`,
  `aabkNoiselessDir_mem_range_transpose`, `aabkNoiseDir_mem_range_transpose`,
  `aabkStepDir_mem_range_transpose`, `aabkDualIter`, `aabkDualIter_zero`, `aabkDualIter_succ`,
  `aabkPrimalIter`, `aabkPrimalIter_def`, `aabkPrimalIter_zero`, `aabkPrimalIter_succ`,
  `aabkDualIter_mem_range_transpose`, `aabkDualIter_mem_subdiff`.
- **Matrix-vector form & conditional moments**: `Papers.arxiv_2607_16003.batchMult`,
  `batchMult_def`, `sum_batchMult_eq`, `batchMatrixG`, `batchMatrixG_def`, `batchMatrixG_apply`,
  `batchMeanObs`, `batchMeanObs_def`, `batchMeanObs_apply`, `aabkStepDir_eq_transpose_mul_G`,
  `integral_batchMult_eq`, `integral_batchMatrixG_diag_eq`,
  `integral_batchMatrixG_diag_eq_coupling`, `condExp_batchMeanObs_sub_sq`,
  `condExp_aabkNoiseDir_norm_sq`.
- **Appendix B batch/noise expectations**: `Papers.arxiv_2607_16003.integral_comp_of_law`,
  `integral_average_of_law`, `integral_average_norm_sq_of_iIndepFun`,
  `integral_inner_aabkStepDir_sub`, `integral_inner_aabkNoiselessDir_aabkNoiseDir_eq_zero`,
  `integral_aabkNoiselessDir_norm_sq_eq`, `integral_aabkNoiselessDir_norm_sq_le`,
  `integral_aabkNoiseDir_norm_sq_eq`, `integral_aabkStepDir_norm_sq_eq`,
  `integral_aabkStepDir_norm_sq_le`.
- **Stochastic process & descent lemma**: `Papers.arxiv_2607_16003.AABKStepAssumptions`,
  `stronglyMeasurable_aabkDualIter`, `stronglyMeasurable_aabkPrimalIter`, `memLp_aabkPrimalIter`,
  `integrable_bregmanDist_aabkIter`, `condExp_bregmanDist_aabkIter_succ_le`,
  `condExp_bregmanDist_aabkIter_succ_le_specMax`, `integral_bregmanDist_aabkIter_succ_le`,
  `integral_bregmanDist_aabkIter_succ_le_specMax`.

## Source correspondence

Formalizes the following parts of `main.tex` (`arXiv:2607.16003v1`):
- Section 2.1 (`\label{eq:dk}`, `\label{eq:update}`, `\label{alg:aabk}`, lines 261–314):
  `aabkStepDir`, `aabkDualIter`, `aabkPrimalIter`.
- Section 4.6 (`\label{rem:matvec}`, lines 719–743): `batchMult`, `batchMatrixG`, `batchMeanObs`,
  `aabkStepDir_eq_transpose_mul_G`, `integral_batchMult_eq`, `integral_batchMatrixG_diag_eq`,
  `integral_batchMatrixG_diag_eq_coupling`, `condExp_batchMeanObs_sub_sq`,
  `condExp_aabkNoiseDir_norm_sq`.
- Appendix B (`\label{app:lemma-details}`, `\label{eq:appB-mean}`–`\label{eq:appB-noise-final}`,
  lines 1034–1299): `integral_comp_of_law`, `integral_average_of_law`,
  `integral_average_norm_sq_of_iIndepFun`, `integral_inner_aabkStepDir_sub`,
  `integral_inner_aabkNoiselessDir_aabkNoiseDir_eq_zero`, `integral_aabkNoiselessDir_norm_sq_eq`,
  `integral_aabkNoiselessDir_norm_sq_le`, `integral_aabkNoiseDir_norm_sq_eq`,
  `integral_aabkStepDir_norm_sq_eq`, `integral_aabkStepDir_norm_sq_le`.
- Section 4.2 (`\label{lem:descent}`, lines 602–655) and Appendix B.6 (lines 1261–1299):
  `AABKStepAssumptions`, `condExp_bregmanDist_aabkIter_succ_le`,
  `condExp_bregmanDist_aabkIter_succ_le_specMax`, `integral_bregmanDist_aabkIter_succ_le`,
  `integral_bregmanDist_aabkIter_succ_le_specMax`.

## Formalization notes

Two implicit hypotheses are required in `\label{lem:descent}` (Section 4.2, lines 602–610 of
`arXiv:2607.16003v1`) and are made explicit in our formalized statements:
1. Step-size admissibility `0 ≤ η_k ≤ 1 / σ_{\max}(T)` (or `0 ≤ η_k ≤ 1 / U` for a spectral
   upper bound `U ≥ σ_{\max}(T)`), used in Appendix B.6 (line 1283) to keep the residual
   coefficient nonnegative when applying the Bregman error bound.
2. Dual initialization `x_0^* ∈ \mathcal{R}(A^\top)`, needed so that every dual iterate `x_k^*`
   remains in `\mathcal{R}(A^\top)` and satisfies the range requirement of
   `HasBregmanErrorBound` (`\label{ass:errorbound}`).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped Matrix NNReal InnerProductSpace ENNReal

namespace Papers.arxiv_2607_16003

/-! ### 1. Algorithm Direction, Dual/Primal Updates, and Matrix-Vector Representation -/

section DirectionAndIterates

/-- The averaged noisy Kaczmarz direction
`d_k = τ⁻¹ ∑_{j=1}^τ w_{i_j} ((⟨a_{i_j}, x⟩ - (b_{i_j} + ε_j)) / ‖a_{i_j}‖^2) a_{i_j}`. -/
noncomputable def aabkStepDir {m n τ : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (w : Fin m → ℝ) (x : EuclideanSpace ℝ (Fin n))
    (idx : Fin τ → Fin m) (eps : Fin τ → ℝ) : EuclideanSpace ℝ (Fin n) :=
  ((τ : ℝ)⁻¹) • ∑ j : Fin τ, (w (idx j) * ((⟪rowVec A (idx j), x⟫_ℝ - (b (idx j) + eps j)) /
    ‖rowVec A (idx j)‖ ^ 2)) • rowVec A (idx j)

/-- Definitional formula for `Papers.arxiv_2607_16003.aabkStepDir`. -/
theorem aabkStepDir_def {m n τ : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (w : Fin m → ℝ) (x : EuclideanSpace ℝ (Fin n))
    (idx : Fin τ → Fin m) (eps : Fin τ → ℝ) : aabkStepDir A b w x idx eps = ((τ : ℝ)⁻¹) •
      ∑ j : Fin τ, (w (idx j) * ((⟪rowVec A (idx j), x⟫_ℝ - (b (idx j) + eps j)) /
        ‖rowVec A (idx j)‖ ^ 2)) • rowVec A (idx j) := rfl

/-- The noiseless part `d_k^{nf}` of the averaged Kaczmarz direction. -/
noncomputable def aabkNoiselessDir {m n τ : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (w : Fin m → ℝ) (x : EuclideanSpace ℝ (Fin n))
    (idx : Fin τ → Fin m) : EuclideanSpace ℝ (Fin n) := ((τ : ℝ)⁻¹) • ∑ j : Fin τ,
  (w (idx j) * ((⟪rowVec A (idx j), x⟫_ℝ - b (idx j)) / ‖rowVec A (idx j)‖ ^ 2)) •
    rowVec A (idx j)

/-- Definitional formula for `Papers.arxiv_2607_16003.aabkNoiselessDir`. -/
theorem aabkNoiselessDir_def {m n τ : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (w : Fin m → ℝ) (x : EuclideanSpace ℝ (Fin n))
    (idx : Fin τ → Fin m) : aabkNoiselessDir A b w x idx = ((τ : ℝ)⁻¹) • ∑ j : Fin τ,
      (w (idx j) * ((⟪rowVec A (idx j), x⟫_ℝ - b (idx j)) / ‖rowVec A (idx j)‖ ^ 2)) •
        rowVec A (idx j) := rfl

/-- The noise part `d_k^{n}` of the averaged Kaczmarz direction. -/
noncomputable def aabkNoiseDir {m n τ : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (w : Fin m → ℝ) (idx : Fin τ → Fin m) (eps : Fin τ → ℝ) : EuclideanSpace ℝ (Fin n) :=
  ((τ : ℝ)⁻¹) • ∑ j : Fin τ, (w (idx j) * (eps j / ‖rowVec A (idx j)‖ ^ 2)) • rowVec A (idx j)

/-- Definitional formula for `Papers.arxiv_2607_16003.aabkNoiseDir`. -/
theorem aabkNoiseDir_def {m n τ : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (w : Fin m → ℝ)
    (idx : Fin τ → Fin m) (eps : Fin τ → ℝ) : aabkNoiseDir A w idx eps = ((τ : ℝ)⁻¹) •
      ∑ j : Fin τ, (w (idx j) * (eps j / ‖rowVec A (idx j)‖ ^ 2)) • rowVec A (idx j) := rfl

/-- At zero noise, `aabkNoiseDir` vanishes. -/
@[simp, grind =]
theorem aabkNoiseDir_zero {m n τ : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (w : Fin m → ℝ)
    (idx : Fin τ → Fin m) : aabkNoiseDir A w idx 0 = 0 := by simp [aabkNoiseDir_def]

/-- Orthogonal-noise splitting `d_k = d_k^{nf} - d_k^{n}`. -/
theorem aabkStepDir_eq_sub {m n τ : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (w : Fin m → ℝ) (x : EuclideanSpace ℝ (Fin n))
    (idx : Fin τ → Fin m) (eps : Fin τ → ℝ) :
    aabkStepDir A b w x idx eps = aabkNoiselessDir A b w x idx - aabkNoiseDir A w idx eps := by
  rw [aabkStepDir_def, aabkNoiselessDir_def, aabkNoiseDir_def, ← smul_sub, ← Finset.sum_sub_distrib]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [← sub_smul]; congr 1; ring

/-- At zero noise, `aabkStepDir` agrees with `aabkNoiselessDir`. -/
@[simp, grind =]
theorem aabkStepDir_zero_eps {m n τ : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (w : Fin m → ℝ) (x : EuclideanSpace ℝ (Fin n))
    (idx : Fin τ → Fin m) : aabkStepDir A b w x idx 0 = aabkNoiselessDir A b w x idx := by
  rw [aabkStepDir_eq_sub, aabkNoiseDir_zero, sub_zero]

private lemma toEuclideanLin_transpose_single {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin m) : Aᵀ.toEuclideanLin (EuclideanSpace.single i 1) = rowVec A i := by
  ext k; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, rowVec_apply]

/-- Every row vector `rowVec A i` lies in the range of `Aᵀ.toEuclideanLin`. -/
theorem rowVec_mem_range_transpose {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    rowVec A i ∈ LinearMap.range Aᵀ.toEuclideanLin :=
  ⟨EuclideanSpace.single i 1, toEuclideanLin_transpose_single A i⟩

/-- The noiseless step direction lies in `LinearMap.range Aᵀ.toEuclideanLin`. -/
theorem aabkNoiselessDir_mem_range_transpose {m n τ : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (w : Fin m → ℝ) (x : EuclideanSpace ℝ (Fin n))
    (idx : Fin τ → Fin m) : aabkNoiselessDir A b w x idx ∈ LinearMap.range Aᵀ.toEuclideanLin := by
  rw [aabkNoiselessDir_def]
  exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j _ ↦
    Submodule.smul_mem _ _ (rowVec_mem_range_transpose A (idx j)))

/-- The noise step direction lies in `LinearMap.range Aᵀ.toEuclideanLin`. -/
theorem aabkNoiseDir_mem_range_transpose {m n τ : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (w : Fin m → ℝ) (idx : Fin τ → Fin m) (eps : Fin τ → ℝ) :
    aabkNoiseDir A w idx eps ∈ LinearMap.range Aᵀ.toEuclideanLin := by
  rw [aabkNoiseDir_def]
  exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j _ ↦
    Submodule.smul_mem _ _ (rowVec_mem_range_transpose A (idx j)))

/-- The AABK step direction lies in `LinearMap.range Aᵀ.toEuclideanLin`. -/
theorem aabkStepDir_mem_range_transpose {m n τ : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (w : Fin m → ℝ) (x : EuclideanSpace ℝ (Fin n))
    (idx : Fin τ → Fin m) (eps : Fin τ → ℝ) :
    aabkStepDir A b w x idx eps ∈ LinearMap.range Aᵀ.toEuclideanLin := by
  rw [aabkStepDir_eq_sub]
  exact Submodule.sub_mem _ (aabkNoiselessDir_mem_range_transpose A b w x idx)
    (aabkNoiseDir_mem_range_transpose A w idx eps)

/-- Dual AABK iterate sequence `x_k^*` on a sample path `(idx, eps)` with step sizes `η`. -/
noncomputable def aabkDualIter {m n τ : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (w : Fin m → ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀Star : EuclideanSpace ℝ (Fin n)) (idx : ℕ → Fin τ → Fin m) (eps : ℕ → Fin τ → ℝ)
    (η : ℕ → ℝ) : ℕ → EuclideanSpace ℝ (Fin n)
  | 0 => x₀Star
  | k + 1 =>
    let xkStar := aabkDualIter A b w f x₀Star idx eps η k
    xkStar - η k • aabkStepDir A b w (gradient (fConj f) xkStar) (idx k) (eps k)

/-- Primal AABK iterate sequence `x_k = ∇f^*(x_k^*)` on a sample path `(idx, eps)` with step
sizes `η`. -/
noncomputable def aabkPrimalIter {m n τ : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (w : Fin m → ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀Star : EuclideanSpace ℝ (Fin n)) (idx : ℕ → Fin τ → Fin m) (eps : ℕ → Fin τ → ℝ)
    (η : ℕ → ℝ) (k : ℕ) : EuclideanSpace ℝ (Fin n) :=
  gradient (fConj f) (aabkDualIter A b w f x₀Star idx eps η k)

/-- Definitional formula for `Papers.arxiv_2607_16003.aabkPrimalIter`. -/
theorem aabkPrimalIter_def {m n τ : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (w : Fin m → ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀Star : EuclideanSpace ℝ (Fin n)) (idx : ℕ → Fin τ → Fin m) (eps : ℕ → Fin τ → ℝ)
    (η : ℕ → ℝ) (k : ℕ) : aabkPrimalIter A b w f x₀Star idx eps η k =
      gradient (fConj f) (aabkDualIter A b w f x₀Star idx eps η k) := rfl

/-- Initial dual iterate `x_0^*`. -/
@[simp, grind =] theorem aabkDualIter_zero {m n τ : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (w : Fin m → ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀Star : EuclideanSpace ℝ (Fin n)) (idx : ℕ → Fin τ → Fin m) (eps : ℕ → Fin τ → ℝ)
    (η : ℕ → ℝ) : aabkDualIter A b w f x₀Star idx eps η 0 = x₀Star := rfl

/-- Recursive dual update `x_{k+1}^* = x_k^* - η_k d_k`. -/
@[simp, grind =] theorem aabkDualIter_succ {m n τ : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (w : Fin m → ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀Star : EuclideanSpace ℝ (Fin n)) (idx : ℕ → Fin τ → Fin m) (eps : ℕ → Fin τ → ℝ)
    (η : ℕ → ℝ) (k : ℕ) : aabkDualIter A b w f x₀Star idx eps η (k + 1) =
      aabkDualIter A b w f x₀Star idx eps η k -
        η k • aabkStepDir A b w (aabkPrimalIter A b w f x₀Star idx eps η k) (idx k) (eps k) := rfl

/-- Initial primal iterate `x_0 = ∇f^*(x_0^*)`. -/
@[simp, grind =] theorem aabkPrimalIter_zero {m n τ : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (w : Fin m → ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀Star : EuclideanSpace ℝ (Fin n)) (idx : ℕ → Fin τ → Fin m) (eps : ℕ → Fin τ → ℝ)
    (η : ℕ → ℝ) : aabkPrimalIter A b w f x₀Star idx eps η 0 = gradient (fConj f) x₀Star := rfl

/-- Primal update `x_{k+1} = ∇f^*(x_{k+1}^*)`. -/
theorem aabkPrimalIter_succ {m n τ : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (w : Fin m → ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀Star : EuclideanSpace ℝ (Fin n)) (idx : ℕ → Fin τ → Fin m) (eps : ℕ → Fin τ → ℝ)
    (η : ℕ → ℝ) (k : ℕ) : aabkPrimalIter A b w f x₀Star idx eps η (k + 1) =
      gradient (fConj f) (aabkDualIter A b w f x₀Star idx eps η (k + 1)) := rfl

/-- Range invariance of dual iterates: if `x_0^* ∈ range Aᵀ`, then `x_k^* ∈ range Aᵀ`. -/
theorem aabkDualIter_mem_range_transpose {m n τ : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (w : Fin m → ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    {x₀Star : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀Star ∈ LinearMap.range Aᵀ.toEuclideanLin)
    (idx : ℕ → Fin τ → Fin m) (eps : ℕ → Fin τ → ℝ) (η : ℕ → ℝ) (k : ℕ) :
    aabkDualIter A b w f x₀Star idx eps η k ∈ LinearMap.range Aᵀ.toEuclideanLin := by
  induction k with
  | zero => exact hx₀
  | succ k ih =>
    rw [aabkDualIter_succ]; exact Submodule.sub_mem _ ih
      (Submodule.smul_mem _ _ (aabkStepDir_mem_range_transpose _ _ _ _ _ _))

/-- Dual iterates belong to `subdiff f` of primal iterates for `1`-strongly convex `f`. -/
theorem aabkDualIter_mem_subdiff {m n τ : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (w : Fin m → ℝ) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : StrongConvexOn Set.univ 1 f) (x₀Star : EuclideanSpace ℝ (Fin n))
    (idx : ℕ → Fin τ → Fin m) (eps : ℕ → Fin τ → ℝ) (η : ℕ → ℝ) (k : ℕ) :
    aabkDualIter A b w f x₀Star idx eps η k ∈
      subdiff f (aabkPrimalIter A b w f x₀Star idx eps η k) :=
  gradient_fConj_mem_subdiff zero_lt_one hf (continuous_of_strongConvexOn_univ zero_le_one hf) _

/-- Batch multiplicity `n_i = #{j : Fin τ | idx j = i}` of row `i` in batch `idx`. -/
def batchMult {m τ : ℕ} (idx : Fin τ → Fin m) (i : Fin m) : ℕ :=
  (Finset.univ.filter fun j ↦ idx j = i).card

/-- Definitional formula for `Papers.arxiv_2607_16003.batchMult`. -/
theorem batchMult_def {m τ : ℕ} (idx : Fin τ → Fin m) (i : Fin m) :
    batchMult idx i = (Finset.univ.filter fun j ↦ idx j = i).card := rfl

/-- Total batch multiplicity equals batch size `τ`. -/
@[simp, grind =]
theorem sum_batchMult_eq {m τ : ℕ} (idx : Fin τ → Fin m) : ∑ i : Fin m, batchMult idx i = τ := by
  simp only [batchMult_def, Finset.card_filter]; rw [Finset.sum_comm]; simp

/-- Real-valued diagonal weighting matrix `G_k = τ⁻¹ N_k W D^{-2}` for batch `idx`. -/
noncomputable def batchMatrixG {m n τ : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (w : Fin m → ℝ) (idx : Fin τ → Fin m) : Matrix (Fin m) (Fin m) ℝ :=
  ((τ : ℝ)⁻¹) • Matrix.diagonal (fun i ↦ (batchMult idx i : ℝ) * w i / ‖rowVec A i‖ ^ 2)

/-- Definitional formula for `Papers.arxiv_2607_16003.batchMatrixG`. -/
theorem batchMatrixG_def {m n τ : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (w : Fin m → ℝ)
    (idx : Fin τ → Fin m) : batchMatrixG A w idx =
      ((τ : ℝ)⁻¹) • Matrix.diagonal (fun i ↦ (batchMult idx i : ℝ) * w i / ‖rowVec A i‖ ^ 2) := rfl

/-- Entrywise evaluation of `Papers.arxiv_2607_16003.batchMatrixG`. -/
@[simp, grind =]
theorem batchMatrixG_apply {m n τ : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (w : Fin m → ℝ)
    (idx : Fin τ → Fin m) (i l : Fin m) : batchMatrixG A w idx i l =
      if i = l then (τ : ℝ)⁻¹ * ((batchMult idx i : ℝ) * w i / ‖rowVec A i‖ ^ 2) else 0 := by
  rw [batchMatrixG_def, Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply]; split_ifs <;> simp

/-- Averaged batch noisy right-hand side vector `\bar{\tilde b}^{(k)}`. -/
noncomputable def batchMeanObs {m τ : ℕ} (b : EuclideanSpace ℝ (Fin m))
    (idx : Fin τ → Fin m) (eps : Fin τ → ℝ) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun i ↦ b i + (batchMult idx i : ℝ)⁻¹ *
    ∑ j ∈ Finset.univ.filter (fun j ↦ idx j = i), eps j)

/-- Definitional formula for `Papers.arxiv_2607_16003.batchMeanObs`. -/
theorem batchMeanObs_def {m τ : ℕ} (b : EuclideanSpace ℝ (Fin m)) (idx : Fin τ → Fin m)
    (eps : Fin τ → ℝ) : batchMeanObs b idx eps = WithLp.toLp 2 (fun i ↦ b i +
      (batchMult idx i : ℝ)⁻¹ * ∑ j ∈ Finset.univ.filter (fun j ↦ idx j = i), eps j) := rfl

/-- Entrywise evaluation of `Papers.arxiv_2607_16003.batchMeanObs`. -/
@[simp, grind =]
theorem batchMeanObs_apply {m τ : ℕ} (b : EuclideanSpace ℝ (Fin m)) (idx : Fin τ → Fin m)
    (eps : Fin τ → ℝ) (i : Fin m) : batchMeanObs b idx eps i = b i + (batchMult idx i : ℝ)⁻¹ *
      ∑ j ∈ Finset.univ.filter (fun j ↦ idx j = i), eps j := rfl

private lemma toEuclideanLin_transpose_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (z : EuclideanSpace ℝ (Fin m)) : Aᵀ.toEuclideanLin z = ∑ i : Fin m, z i • rowVec A i := by
  ext k
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Finset.sum_apply,
    rowVec_apply, mul_comm]

/-- Matrix-vector representation `d_k = Aᵀ G_k (A x - \bar{\tilde b}^{(k)})`
(`\label{rem:matvec}`). -/
theorem aabkStepDir_eq_transpose_mul_G {m n τ : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (w : Fin m → ℝ) (x : EuclideanSpace ℝ (Fin n))
    (idx : Fin τ → Fin m) (eps : Fin τ → ℝ) :
    aabkStepDir A b w x idx eps = Aᵀ.toEuclideanLin
      ((batchMatrixG A w idx).toEuclideanLin (A.toEuclideanLin x - batchMeanObs b idx eps)) := by
  rw [toEuclideanLin_transpose_apply, aabkStepDir_def]
  have hcoord : ∀ i : Fin m,
      ((batchMatrixG A w idx).toEuclideanLin (A.toEuclideanLin x - batchMeanObs b idx eps)) i =
        (τ : ℝ)⁻¹ * ∑ j ∈ Finset.univ.filter (fun j ↦ idx j = i),
          w i * ((⟪rowVec A i, x⟫_ℝ - (b i + eps j)) / ‖rowVec A i‖ ^ 2) := fun i ↦ by
    change ((batchMatrixG A w idx) *ᵥ (A.toEuclideanLin x - batchMeanObs b idx eps).ofLp) i = _
    rw [Matrix.mulVec, dotProduct]
    simp only [batchMatrixG_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte, WithLp.ofLp_sub, Pi.sub_apply, batchMeanObs_apply, ← inner_rowVec_eq]
    by_cases hmult : batchMult idx i = 0
    · have hemp : Finset.univ.filter (fun j ↦ idx j = i) = ∅ :=
        Finset.card_eq_zero.mp (by simpa [batchMult_def] using hmult)
      simp [hmult, hemp]
    · have hne : (batchMult idx i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hmult
      have hsc : ∑ _ ∈ Finset.univ.filter (fun j ↦ idx j = i), (⟪rowVec A i, x⟫_ℝ - b i) =
          (batchMult idx i : ℝ) * (⟪rowVec A i, x⟫_ℝ - b i) := by
        rw [Finset.sum_const, nsmul_eq_mul, batchMult_def]
      have hse : (batchMult idx i : ℝ) * ((batchMult idx i : ℝ)⁻¹ *
          ∑ j ∈ Finset.univ.filter (fun j ↦ idx j = i), eps j) =
          ∑ j ∈ Finset.univ.filter (fun j ↦ idx j = i), eps j := by
        rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]
      simp_rw [show ∀ j : Fin τ, w i * ((⟪rowVec A i, x⟫_ℝ - (b i + eps j)) /
          ‖rowVec A i‖ ^ 2) = w i / ‖rowVec A i‖ ^ 2 * ((⟪rowVec A i, x⟫_ℝ - b i) - eps j) from
        fun _ ↦ by ring]
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, hsc, ← hse]; field_simp; ring
  have hfib : (∑ j : Fin τ, (w (idx j) * ((⟪rowVec A (idx j), x⟫_ℝ - (b (idx j) + eps j)) /
        ‖rowVec A (idx j)‖ ^ 2)) • rowVec A (idx j)) =
      ∑ i : Fin m, (∑ j ∈ Finset.univ.filter (fun j ↦ idx j = i),
        w i * ((⟪rowVec A i, x⟫_ℝ - (b i + eps j)) / ‖rowVec A i‖ ^ 2)) • rowVec A i := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := idx) (s := Finset.univ) (t := Finset.univ)
      (fun j _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.sum_smul]
    exact Finset.sum_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2]
  rw [hfib, Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [hcoord i, ← smul_smul]

private lemma inner_aabkStepDir_sub_eq {m n τ : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {b : EuclideanSpace ℝ (Fin m)} {xHat : EuclideanSpace ℝ (Fin n)}
    (hxHat : A.toEuclideanLin xHat = b) (w : Fin m → ℝ) (x : EuclideanSpace ℝ (Fin n))
    (idx : Fin τ → Fin m) (eps : Fin τ → ℝ) :
    ⟪aabkStepDir A b w x idx eps, xHat - x⟫_ℝ = -(τ : ℝ)⁻¹ * ∑ j : Fin τ,
      w (idx j) * (A.toEuclideanLin x - b) (idx j) ^ 2 / ‖rowVec A (idx j)‖ ^ 2 +
      (τ : ℝ)⁻¹ * ∑ j : Fin τ,
        (w (idx j) * (A.toEuclideanLin x - b) (idx j) / ‖rowVec A (idx j)‖ ^ 2) * eps j := by
  rw [aabkStepDir_def, real_inner_smul_left, sum_inner]
  have hterm : ∀ j : Fin τ, ⟪(w (idx j) * ((⟪rowVec A (idx j), x⟫_ℝ - (b (idx j) + eps j)) /
        ‖rowVec A (idx j)‖ ^ 2)) • rowVec A (idx j), xHat - x⟫_ℝ =
      -(w (idx j) * (A.toEuclideanLin x - b) (idx j) ^ 2 / ‖rowVec A (idx j)‖ ^ 2) +
        (w (idx j) * (A.toEuclideanLin x - b) (idx j) / ‖rowVec A (idx j)‖ ^ 2) * eps j :=
    fun j ↦ by
      have hneg : ⟪rowVec A (idx j), xHat - x⟫_ℝ = -(A.toEuclideanLin x - b) (idx j) := by
        rw [inner_sub_right, inner_rowVec_eq, inner_rowVec_eq, hxHat]; simp
      rw [real_inner_smul_left, hneg, inner_rowVec_eq]
      have hsub : (A.toEuclideanLin x).ofLp (idx j) - (b.ofLp (idx j) + eps j) =
          (A.toEuclideanLin x - b) (idx j) - eps j := by
        simp only [WithLp.ofLp_sub, Pi.sub_apply]; ring
      change w (idx j) * (((A.toEuclideanLin x).ofLp (idx j) - (b.ofLp (idx j) + eps j)) /
          ‖rowVec A (idx j)‖ ^ 2) * (-(A.toEuclideanLin x - b) (idx j)) = _
      rw [hsub]; ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_neg_distrib]; ring

private lemma aabkStepDir_norm_le {m n τ : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (w : Fin m → ℝ) (x : EuclideanSpace ℝ (Fin n))
    (idx : Fin τ → Fin m) (eps : Fin τ → ℝ) : ‖aabkStepDir A b w x idx eps‖ ≤
      (τ : ℝ)⁻¹ * (∑ i : Fin m, |w i| * ‖rowVec A i‖ / ‖rowVec A i‖ ^ 2) *
        ((τ : ℝ) * ((∑ i : Fin m, ‖rowVec A i‖) * ‖x‖ + ∑ i : Fin m, |b i|) +
          ∑ j : Fin τ, |eps j|) := by
  rw [aabkStepDir_def, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  set Cw : ℝ := ∑ i : Fin m, |w i| * ‖rowVec A i‖ / ‖rowVec A i‖ ^ 2
  set Ca : ℝ := ∑ i : Fin m, ‖rowVec A i‖; set Cb : ℝ := ∑ i : Fin m, |b i|
  have hCw_nn : 0 ≤ Cw := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hterm : ∀ j : Fin τ, ‖(w (idx j) * ((⟪rowVec A (idx j), x⟫_ℝ - (b (idx j) + eps j)) /
      ‖rowVec A (idx j)‖ ^ 2)) • rowVec A (idx j)‖ ≤ Cw * (Ca * ‖x‖ + Cb + |eps j|) := fun j ↦ by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_div, abs_pow, sq_abs]
    have h1 := Finset.single_le_sum (f := fun i : Fin m ↦ |w i| * ‖rowVec A i‖ / ‖rowVec A i‖ ^ 2)
      (fun _ _ ↦ by positivity) (Finset.mem_univ (idx j))
    have ha := Finset.single_le_sum (f := fun i : Fin m ↦ ‖rowVec A i‖)
      (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ (idx j))
    have hb := Finset.single_le_sum (f := fun i : Fin m ↦ |b i|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ (idx j))
    have h2 : |⟪rowVec A (idx j), x⟫_ℝ - (b (idx j) + eps j)| ≤ Ca * ‖x‖ + Cb + |eps j| :=
      (abs_sub _ _).trans ((add_le_add (abs_real_inner_le_norm _ _) (abs_add_le _ _)).trans
        (by linarith [mul_le_mul_of_nonneg_right ha (norm_nonneg x)]))
    calc |w (idx j)| * (|⟪rowVec A (idx j), x⟫_ℝ - (b (idx j) + eps j)| /
            ‖rowVec A (idx j)‖ ^ 2) * ‖rowVec A (idx j)‖
        = (|w (idx j)| * ‖rowVec A (idx j)‖ / ‖rowVec A (idx j)‖ ^ 2) *
            |⟪rowVec A (idx j), x⟫_ℝ - (b (idx j) + eps j)| := by ring
      _ ≤ Cw * (Ca * ‖x‖ + Cb + |eps j|) := mul_le_mul h1 h2 (abs_nonneg _) hCw_nn
  have hsum : ‖∑ j : Fin τ, (w (idx j) * ((⟪rowVec A (idx j), x⟫_ℝ - (b (idx j) + eps j)) /
        ‖rowVec A (idx j)‖ ^ 2)) • rowVec A (idx j)‖ ≤
      Cw * ((τ : ℝ) * (Ca * ‖x‖ + Cb) + ∑ j : Fin τ, |eps j|) :=
    (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ ↦ hterm j).trans_eq (by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin,
        nsmul_eq_mul]))
  exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by ring)

end DirectionAndIterates

/-! ### 2. I.I.D. Batch Expectations and Appendix B Identities -/

section BatchMoments

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

private lemma discrete_comp_eq_sum_indicator {E : Type*} [AddCommMonoid E]
    {m : ℕ} (I : Ω → Fin m) (g : Fin m → E) (ω : Ω) :
    g (I ω) = ∑ i : Fin m, (I ⁻¹' {i}).indicator (fun _ ↦ g i) ω := by
  simp_rw [show ∀ i : Fin m, (I ⁻¹' {i}).indicator (fun _ ↦ g i) ω =
    if i = I ω then g i else 0 from fun i ↦ by simp [Set.indicator, eq_comm]]; simp

private lemma stronglyMeasurable_discrete_comp {E : Type*} [NormedAddCommGroup E]
    {m : ℕ} {I : Ω → Fin m} (hI : Measurable[mΩ] I) (g : Fin m → E) :
    StronglyMeasurable[mΩ] (fun ω ↦ g (I ω)) := by
  rw [show (fun ω ↦ g (I ω)) = fun ω ↦ ∑ i : Fin m, (I ⁻¹' {i}).indicator (fun _ ↦ g i) ω from
    funext (discrete_comp_eq_sum_indicator I g)]
  exact Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦
    stronglyMeasurable_const.indicator (hI (measurableSet_singleton i))

private lemma integrable_discrete_comp {E : Type*} [IsFiniteMeasure μ] [NormedAddCommGroup E]
    {m : ℕ} {I : Ω → Fin m} (hI : Measurable I) (g : Fin m → E) :
    Integrable (fun ω ↦ g (I ω)) μ := by
  rw [show (fun ω ↦ g (I ω)) = fun ω ↦ ∑ i : Fin m, (I ⁻¹' {i}).indicator (fun _ ↦ g i) ω from
    funext (discrete_comp_eq_sum_indicator I g)]
  exact integrable_finsetSum Finset.univ fun i _ ↦
    (integrable_const (g i)).indicator (hI (measurableSet_singleton i))

private lemma integrable_discrete_pair_comp {E : Type*} [IsFiniteMeasure μ]
    [NormedAddCommGroup E] {m : ℕ} {I J : Ω → Fin m} (hI : Measurable I)
    (hJ : Measurable J) (g : Fin m → Fin m → E) : Integrable (fun ω ↦ g (I ω) (J ω)) μ := by
  rw [show (fun ω ↦ g (I ω) (J ω)) = fun ω ↦ ∑ p : Fin m × Fin m,
      ((fun ω ↦ (I ω, J ω)) ⁻¹' {p}).indicator (fun _ ↦ g p.1 p.2) ω from funext fun ω ↦ by
    simp_rw [show ∀ p : Fin m × Fin m, ((fun ω ↦ (I ω, J ω)) ⁻¹' {p}).indicator (fun _ ↦
      g p.1 p.2) ω = if (I ω, J ω) = p then g p.1 p.2 else 0 from fun p ↦ by simp [Set.indicator]]
    simp]
  exact integrable_finsetSum Finset.univ fun p _ ↦
    (integrable_const (g p.1 p.2)).indicator ((hI.prodMk hJ) (measurableSet_singleton p))

private lemma integrable_batch_weight_mul {m τ : ℕ} {I : Fin τ → Ω → Fin m}
    (hI_meas : ∀ j, Measurable (I j)) (c : (Fin τ → Fin m) → ℝ) {ξ : Ω → ℝ}
    (hξ : Integrable ξ μ) : Integrable (fun ω ↦ c (fun r ↦ I r ω) * ξ ω) μ := by
  obtain ⟨M, hM⟩ := Finite.exists_le (fun idx : Fin τ → Fin m ↦ ‖c idx‖)
  have hcm : AEStronglyMeasurable (fun ω ↦ c (fun r ↦ I r ω)) μ := (Measurable.of_discrete
    (f := c).comp (Measurable.of_eval hI_meas)).stronglyMeasurable.aestronglyMeasurable
  simpa only [mul_comm (ξ _)] using hξ.mul_bdd hcm (Eventually.of_forall fun ω ↦ hM _)

private lemma integral_batch_weight_mul_eq_zero [IsFiniteMeasure μ] {m τ : ℕ}
    {I : Fin τ → Ω → Fin m} (hI_meas : ∀ j, Measurable (I j)) (c : (Fin τ → Fin m) → ℝ)
    {ξ : Ω → ℝ} (hξ : Integrable ξ μ)
    (hξ_mean : μ[ξ | MeasurableSpace.comap (fun ω l ↦ I l ω) inferInstance] =ᵐ[μ] 0) :
    ∫ ω, c (fun r ↦ I r ω) * ξ ω ∂μ = 0 := by
  have hm_le : MeasurableSpace.comap (fun ω l ↦ I l ω) inferInstance ≤ mΩ :=
    (Measurable.of_eval hI_meas).comap_le
  have hce := condExp_mul_of_stronglyMeasurable_left
    ((Measurable.of_discrete (f := c).comp (comap_measurable _)).stronglyMeasurable)
    (integrable_batch_weight_mul hI_meas c hξ) hξ
  change μ[fun ω ↦ c (fun r ↦ I r ω) * ξ ω | _] =ᵐ[μ]
    fun ω ↦ c (fun r ↦ I r ω) * μ[ξ | _] ω at hce
  have hzero : μ[fun ω ↦ c (fun r ↦ I r ω) * ξ ω |
      MeasurableSpace.comap (fun ω l ↦ I l ω) inferInstance] =ᵐ[μ] 0 := by
    filter_upwards [hce, hξ_mean] with ω h1 h2
    simp only [Pi.zero_apply] at h2 ⊢; rw [h1, h2, mul_zero]
  rw [← integral_condExp hm_le, integral_congr_ae hzero]; simp

/-- Single-draw expectation identity (`\label{eq:appB-mean}`):
`∫ ω, g (I ω) ∂μ = ∑ i, p i • g i`. -/
theorem integral_comp_of_law {E : Type*} [IsFiniteMeasure μ] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {m : ℕ} {I : Ω → Fin m} {p : Fin m → ℝ}
    (hI : Measurable I) (hI_law : ∀ i, μ.real (I ⁻¹' {i}) = p i) (g : Fin m → E) :
    ∫ ω, g (I ω) ∂μ = ∑ i : Fin m, p i • g i := by
  rw [show (fun ω ↦ g (I ω)) = fun ω ↦ ∑ i : Fin m, (I ⁻¹' {i}).indicator (fun _ ↦ g i) ω from
    funext (discrete_comp_eq_sum_indicator I g), integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_indicator_const (g i) (hI (measurableSet_singleton i)), hI_law i]
  · exact fun i _ ↦ (integrable_const (g i)).indicator (hI (measurableSet_singleton i))

/-- Mean of an average of `τ` identically distributed draws (`\label{eq:appB-average}`). -/
theorem integral_average_of_law {E : Type*} [IsFiniteMeasure μ] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {m τ : ℕ} (hτ : 0 < τ) {I : Fin τ → Ω → Fin m}
    {p : Fin m → ℝ} (hI_meas : ∀ j, Measurable (I j))
    (hI_law : ∀ j i, μ.real (I j ⁻¹' {i}) = p i) (g : Fin m → E) :
    ∫ ω, ((τ : ℝ)⁻¹ • ∑ j : Fin τ, g (I j ω)) ∂μ = ∑ i : Fin m, p i • g i := by
  rw [integral_smul,
    integral_finsetSum Finset.univ fun j _ ↦ integrable_discrete_comp (hI_meas j) g]
  have hterm : ∀ j : Fin τ, ∫ ω, g (I j ω) ∂μ = ∑ i : Fin m, p i • g i :=
    fun j ↦ integral_comp_of_law (hI_meas j) (hI_law j) g
  simp_rw [hterm, Finset.sum_const, Finset.card_fin, ← Nat.cast_smul_eq_nsmul ℝ]
  rw [smul_smul, inv_mul_cancel₀ (Nat.cast_pos.mpr hτ).ne', one_smul]

/-- Second moment of an average of `τ` i.i.d. draws (`\label{eq:appB-secondmoment}`). -/
theorem integral_average_norm_sq_of_iIndepFun {E : Type*} [IsProbabilityMeasure μ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m τ : ℕ} (hτ : 0 < τ)
    {I : Fin τ → Ω → Fin m} {p : Fin m → ℝ} (hI_meas : ∀ j, Measurable (I j))
    (hI_indep : iIndepFun I μ) (hI_law : ∀ j i, μ.real (I j ⁻¹' {i}) = p i) (g : Fin m → E) :
    ∫ ω, ‖((τ : ℝ)⁻¹ • ∑ j : Fin τ, g (I j ω))‖ ^ 2 ∂μ =
      (τ : ℝ)⁻¹ * (∑ i : Fin m, p i * ‖g i‖ ^ 2) +
        ((τ : ℝ) - 1) / (τ : ℝ) * ‖∑ i : Fin m, p i • g i‖ ^ 2 := by
  have hint_pair : ∀ j l : Fin τ, Integrable (fun ω ↦ ⟪g (I j ω), g (I l ω)⟫_ℝ) μ :=
    fun j l ↦ integrable_discrete_pair_comp (hI_meas j) (hI_meas l) (fun i₁ i₂ ↦ ⟪g i₁, g i₂⟫_ℝ)
  have hexp : ∀ ω, ‖((τ : ℝ)⁻¹ • ∑ j : Fin τ, g (I j ω))‖ ^ 2 =
      ((τ : ℝ)⁻¹) ^ 2 * ∑ j : Fin τ, ∑ l : Fin τ, ⟪g (I j ω), g (I l ω)⟫_ℝ := fun ω ↦ by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_pow,
      ← real_inner_self_eq_norm_sq, sum_inner]
    exact congrArg _ (Finset.sum_congr rfl fun j _ ↦ inner_sum _ _ _)
  simp_rw [hexp]; rw [integral_const_mul, integral_finsetSum Finset.univ fun j _ ↦
    integrable_finsetSum Finset.univ fun l _ ↦ hint_pair j l]
  have hterm : ∀ j l : Fin τ, ∫ ω, ⟪g (I j ω), g (I l ω)⟫_ℝ ∂μ =
      if j = l then ∑ i : Fin m, p i * ‖g i‖ ^ 2 else ‖∑ i : Fin m, p i • g i‖ ^ 2 := by
    intro j l; by_cases hjl : j = l
    · subst hjl; simp only [↓reduceIte, real_inner_self_eq_norm_sq]
      simpa only [smul_eq_mul] using integral_comp_of_law (hI_meas j) (hI_law j) (fun i ↦ ‖g i‖ ^ 2)
    · simp only [hjl, ↓reduceIte]; have hind := hI_indep.indepFun hjl
      have hdecomp : ∀ ω, ⟪g (I j ω), g (I l ω)⟫_ℝ = ∑ i₁ : Fin m, ∑ i₂ : Fin m,
          (I j ⁻¹' {i₁} ∩ I l ⁻¹' {i₂}).indicator (fun _ ↦ ⟪g i₁, g i₂⟫_ℝ) ω := fun ω ↦ by
        rw [show ⟪g (I j ω), g (I l ω)⟫_ℝ =
            ⟪∑ i₁ : Fin m, (I j ⁻¹' {i₁}).indicator (fun _ ↦ g i₁) ω,
              ∑ i₂ : Fin m, (I l ⁻¹' {i₂}).indicator (fun _ ↦ g i₂) ω⟫_ℝ by
            rw [← discrete_comp_eq_sum_indicator, ← discrete_comp_eq_sum_indicator],
          sum_inner]; refine Finset.sum_congr rfl fun i₁ _ ↦ ?_; rw [inner_sum]
        exact Finset.sum_congr rfl fun i₂ _ ↦ by
          by_cases h₁ : ω ∈ I j ⁻¹' {i₁} <;> by_cases h₂ : ω ∈ I l ⁻¹' {i₂} <;>
            simp [Set.indicator, h₁, h₂]
      simp_rw [hdecomp]
      have hint_ind : ∀ i₁ i₂ : Fin m, Integrable
          ((I j ⁻¹' {i₁} ∩ I l ⁻¹' {i₂}).indicator (fun _ ↦ ⟪g i₁, g i₂⟫_ℝ)) μ := fun i₁ i₂ ↦
        (integrable_const _).indicator
          ((hI_meas j (measurableSet_singleton i₁)).inter (hI_meas l (measurableSet_singleton i₂)))
      rw [integral_finsetSum Finset.univ fun i₁ _ ↦
        integrable_finsetSum Finset.univ fun i₂ _ ↦ hint_ind i₁ i₂]
      simp_rw [fun i₁ : Fin m ↦ show ∫ ω, ∑ i₂ : Fin m,
          (I j ⁻¹' {i₁} ∩ I l ⁻¹' {i₂}).indicator (fun _ ↦ ⟪g i₁, g i₂⟫_ℝ) ω ∂μ =
          ∑ i₂ : Fin m, (p i₁ * p i₂) * ⟪g i₁, g i₂⟫_ℝ by
        rw [integral_finsetSum Finset.univ fun i₂ _ ↦ hint_ind i₁ i₂]
        refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
        rw [integral_indicator_const _ ((hI_meas j (measurableSet_singleton i₁)).inter
          (hI_meas l (measurableSet_singleton i₂))), smul_eq_mul, measureReal_def,
          hind.measure_inter_preimage_eq_mul _ _ (measurableSet_singleton i₁)
            (measurableSet_singleton i₂), ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def,
          hI_law j i₁, hI_law l i₂]]
      rw [← real_inner_self_eq_norm_sq, sum_inner]; refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
      rw [inner_sum]; exact Finset.sum_congr rfl fun i₂ _ ↦ by
        rw [real_inner_smul_left, real_inner_smul_right]; ring
  have hsum_if : ∀ j : Fin τ, (∑ l : Fin τ, ∫ ω, ⟪g (I j ω), g (I l ω)⟫_ℝ ∂μ) =
      ∑ i : Fin m, p i * ‖g i‖ ^ 2 + ((τ : ℝ) - 1) * ‖∑ i : Fin m, p i • g i‖ ^ 2 := fun j ↦ by
    have hsplit : ∀ l : Fin τ, ∫ ω, ⟪g (I j ω), g (I l ω)⟫_ℝ ∂μ = ‖∑ i : Fin m, p i • g i‖ ^ 2 +
        if l = j then (∑ i : Fin m, p i * ‖g i‖ ^ 2 - ‖∑ i : Fin m, p i • g i‖ ^ 2) else 0 :=
      fun l ↦ by rw [hterm j l]; split_ifs with h1 h2 h2 <;> [subst h1; exact absurd h1.symm h2;
        exact absurd h2.symm h1; skip] <;> ring
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
  simp_rw [integral_finsetSum Finset.univ (fun l _ ↦ hint_pair _ l), hsum_if, Finset.sum_const,
    Finset.card_fin, nsmul_eq_mul]
  have hτ_ne : (τ : ℝ) ≠ 0 := (Nat.cast_pos.mpr hτ).ne'
  field_simp

private lemma batchMult_eq_sum_indicator {m τ : ℕ} (I : Fin τ → Ω → Fin m)
    (i : Fin m) (ω : Ω) : (batchMult (fun j ↦ I j ω) i : ℝ) =
      ∑ j : Fin τ, (I j ⁻¹' {i}).indicator (fun _ ↦ (1 : ℝ)) ω := by
  rw [batchMult_def, Finset.card_filter, Nat.cast_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by by_cases h : I j ω = i <;> simp [Set.indicator, h]

private lemma integrable_batchMult [IsFiniteMeasure μ] {m τ : ℕ} {I : Fin τ → Ω → Fin m}
    (hI_meas : ∀ j, Measurable (I j)) (i : Fin m) :
    Integrable (fun ω ↦ (batchMult (fun j ↦ I j ω) i : ℝ)) μ := by
  rw [show (fun ω ↦ (batchMult (fun j ↦ I j ω) i : ℝ)) =
      fun ω ↦ ∑ j : Fin τ, (I j ⁻¹' {i}).indicator (fun _ ↦ (1 : ℝ)) ω from
    funext (batchMult_eq_sum_indicator I i)]
  exact integrable_finsetSum Finset.univ fun j _ ↦
    (integrable_const (1 : ℝ)).indicator (hI_meas j (measurableSet_singleton i))

/-- Expected batch multiplicity `E[n_i] = τ * p_i` (`\label{rem:matvec}`). -/
theorem integral_batchMult_eq [IsFiniteMeasure μ] {m τ : ℕ} {I : Fin τ → Ω → Fin m}
    {p : Fin m → ℝ} (hI_meas : ∀ j, Measurable (I j))
    (hI_law : ∀ j i, μ.real (I j ⁻¹' {i}) = p i) (i : Fin m) :
    ∫ ω, (batchMult (fun j ↦ I j ω) i : ℝ) ∂μ = (τ : ℝ) * p i := by
  simp_rw [batchMult_eq_sum_indicator]
  rw [integral_finsetSum Finset.univ fun j _ ↦
    (integrable_const (1 : ℝ)).indicator (hI_meas j (measurableSet_singleton i))]
  have hterm : ∀ j : Fin τ, ∫ ω, (I j ⁻¹' {i}).indicator (fun _ ↦ (1 : ℝ)) ω ∂μ = p i :=
    fun j ↦ by rw [integral_indicator_const (1 : ℝ) (hI_meas j (measurableSet_singleton i)),
      smul_eq_mul, mul_one, hI_law j i]
  simp [hterm]

/-- Expected diagonal entry of `batchMatrixG`:
`E[(G_k)_{i,i}] = p_i w_i / ‖a_i‖^2` (`\label{rem:matvec}`). -/
theorem integral_batchMatrixG_diag_eq [IsFiniteMeasure μ] {m n τ : ℕ} (hτ : 0 < τ)
    (A : Matrix (Fin m) (Fin n) ℝ) (w : Fin m → ℝ) {I : Fin τ → Ω → Fin m} {p : Fin m → ℝ}
    (hI_meas : ∀ j, Measurable (I j)) (hI_law : ∀ j i, μ.real (I j ⁻¹' {i}) = p i)
    (i : Fin m) : ∫ ω, batchMatrixG A w (fun j ↦ I j ω) i i ∂μ = p i * w i / ‖rowVec A i‖ ^ 2 := by
  simp_rw [show ∀ ω, batchMatrixG A w (fun j ↦ I j ω) i i =
      ((τ : ℝ)⁻¹ * (w i / ‖rowVec A i‖ ^ 2)) * (batchMult (fun j ↦ I j ω) i : ℝ) from
    fun _ ↦ by simp only [batchMatrixG_apply, ↓reduceIte]; ring]
  rw [integral_const_mul, integral_batchMult_eq hI_meas hI_law i]
  have hτ_ne : (τ : ℝ) ≠ 0 := (Nat.cast_pos.mpr hτ).ne'
  field_simp

/-- Under `IsCoupling A p w α`, `E[(G_k)_{i,i}] = α / ‖A‖_F^2` (`\label{rem:matvec}`). -/
theorem integral_batchMatrixG_diag_eq_coupling [IsFiniteMeasure μ] {m n τ : ℕ} (hτ : 0 < τ)
    {A : Matrix (Fin m) (Fin n) ℝ} {p w : Fin m → ℝ} {α : ℝ} (hcoup : IsCoupling A p w α)
    {I : Fin τ → Ω → Fin m} (hI_meas : ∀ j, Measurable (I j))
    (hI_law : ∀ j i, μ.real (I j ⁻¹' {i}) = p i) (i : Fin m) :
    ∫ ω, batchMatrixG A w (fun j ↦ I j ω) i i ∂μ = α / frobNormSq A := by
  rw [integral_batchMatrixG_diag_eq hτ A w hI_meas hI_law i, hcoup.coupling_eq i]

private lemma condExp_batch_double_sum {m τ : ℕ} {I : Fin τ → Ω → Fin m}
    {ε : Fin τ → Ω → ℝ} {σ : Fin m → ℝ} (hI_meas : ∀ j, Measurable (I j))
    (hε_memLp : ∀ j, MemLp (ε j) 2 μ)
    (hε_var : ∀ j, μ[fun ω ↦ (ε j ω) ^ 2 |
      MeasurableSpace.comap (fun ω l ↦ I l ω) inferInstance] =ᵐ[μ] fun ω ↦ (σ (I j ω)) ^ 2)
    (hε_uncorr : ∀ j l, j ≠ l → μ[fun ω ↦ ε j ω * ε l ω |
      MeasurableSpace.comap (fun ω r ↦ I r ω) inferInstance] =ᵐ[μ] 0)
    (c : Fin τ → Fin τ → (Fin τ → Fin m) → ℝ) :
    μ[fun ω ↦ ∑ j : Fin τ, ∑ l : Fin τ, c j l (fun r ↦ I r ω) * (ε j ω * ε l ω) |
      MeasurableSpace.comap (fun ω r ↦ I r ω) inferInstance] =ᵐ[μ]
      fun ω ↦ ∑ j : Fin τ, c j j (fun r ↦ I r ω) * (σ (I j ω)) ^ 2 := by
  set mI : MeasurableSpace Ω := MeasurableSpace.comap (fun ω r ↦ I r ω) inferInstance
  have hc_mI : ∀ j l, Measurable[mI] (fun ω ↦ c j l (fun r ↦ I r ω)) := fun j l ↦
    (Measurable.of_discrete (f := c j l)).comp (comap_measurable _)
  have hprod_int : ∀ j l : Fin τ, Integrable (fun ω ↦ ε j ω * ε l ω) μ :=
    fun j l ↦ (hε_memLp j).integrable_mul (hε_memLp l)
  have hterm_int : ∀ j l : Fin τ, Integrable (fun ω ↦ c j l (fun r ↦ I r ω) * (ε j ω * ε l ω)) μ :=
    fun j l ↦ integrable_batch_weight_mul hI_meas (c j l) (hprod_int j l)
  have hsum_ce := condExp_finsetSum (s := Finset.univ) (μ := μ) (m := mI)
    (f := fun j ω ↦ ∑ l : Fin τ, c j l (fun r ↦ I r ω) * (ε j ω * ε l ω))
    (fun j _ ↦ integrable_finsetSum Finset.univ fun l _ ↦ hterm_int j l)
  have hinner_ce : ∀ j : Fin τ,
      μ[fun ω ↦ ∑ l : Fin τ, c j l (fun r ↦ I r ω) * (ε j ω * ε l ω) | mI] =ᵐ[μ]
        fun ω ↦ c j j (fun r ↦ I r ω) * (σ (I j ω)) ^ 2 := fun j ↦ by
    have hsum_l := condExp_finsetSum (s := Finset.univ) (μ := μ) (m := mI)
      (f := fun l ω ↦ c j l (fun r ↦ I r ω) * (ε j ω * ε l ω)) (fun l _ ↦ hterm_int j l)
    have hterm_l : ∀ l : Fin τ, μ[fun ω ↦ c j l (fun r ↦ I r ω) * (ε j ω * ε l ω) | mI] =ᵐ[μ]
        fun ω ↦ if j = l then c j j (fun r ↦ I r ω) * (σ (I j ω)) ^ 2 else 0 := fun l ↦ by
      have hpull := condExp_mul_of_stronglyMeasurable_left (μ := μ) (m := mI)
        (hc_mI j l).stronglyMeasurable (hterm_int j l) (hprod_int j l)
      change μ[fun ω ↦ c j l (fun r ↦ I r ω) * (ε j ω * ε l ω) | mI] =ᵐ[μ]
        fun ω ↦ c j l (fun r ↦ I r ω) * μ[fun ω' ↦ ε j ω' * ε l ω' | mI] ω at hpull
      by_cases hjl : j = l
      · subst hjl; filter_upwards [hpull, hε_var j] with ω h1 h2; simp only [↓reduceIte]
        rw [h1, show μ[fun ω' ↦ ε j ω' * ε j ω' | mI] = μ[fun ω' ↦ (ε j ω') ^ 2 | mI] from
          congrArg (μ[· | mI]) (funext fun ω' ↦ (sq (ε j ω')).symm), h2]
      · filter_upwards [hpull, hε_uncorr j l hjl] with ω h1 h2
        simp only [hjl, ↓reduceIte, Pi.zero_apply] at h2 ⊢; rw [h1, h2, mul_zero]
    rw [show (fun ω ↦ ∑ l : Fin τ, c j l (fun r ↦ I r ω) * (ε j ω * ε l ω)) =
        ∑ l : Fin τ, fun ω ↦ c j l (fun r ↦ I r ω) * (ε j ω * ε l ω) by ext; simp]
    filter_upwards [hsum_l, ae_all_iff.mpr hterm_l] with ω h1 h2
    rw [h1, Finset.sum_apply]; simp [h2]
  rw [show (fun ω ↦ ∑ j : Fin τ, ∑ l : Fin τ, c j l (fun r ↦ I r ω) * (ε j ω * ε l ω)) =
      ∑ j : Fin τ, fun ω ↦ ∑ l : Fin τ, c j l (fun r ↦ I r ω) * (ε j ω * ε l ω) by ext; simp]
  filter_upwards [hsum_ce, ae_all_iff.mpr hinner_ce] with ω h1 h2
  rw [h1, Finset.sum_apply]; exact Finset.sum_congr rfl fun j _ ↦ h2 j

/-- Conditional variance of the batch-averaged observation noise given the batch indices
(`\label{rem:matvec}`): `E[(b̄_i - b_i)^2 | B] = σ_i^2 / n_i` (`0` when `n_i = 0`). -/
theorem condExp_batchMeanObs_sub_sq {m τ : ℕ} (b : EuclideanSpace ℝ (Fin m))
    (σ : Fin m → ℝ) {I : Fin τ → Ω → Fin m} {ε : Fin τ → Ω → ℝ}
    (hI_meas : ∀ j, Measurable (I j)) (hε_memLp : ∀ j, MemLp (ε j) 2 μ)
    (hε_var : ∀ j, μ[fun ω ↦ (ε j ω) ^ 2 |
      MeasurableSpace.comap (fun ω l ↦ I l ω) inferInstance] =ᵐ[μ] fun ω ↦ (σ (I j ω)) ^ 2)
    (hε_uncorr : ∀ j l, j ≠ l → μ[fun ω ↦ ε j ω * ε l ω |
      MeasurableSpace.comap (fun ω r ↦ I r ω) inferInstance] =ᵐ[μ] 0) (i : Fin m) :
    μ[fun ω ↦ (batchMeanObs b (fun j ↦ I j ω) (fun j ↦ ε j ω) i - b i) ^ 2 |
      MeasurableSpace.comap (fun ω l ↦ I l ω) inferInstance] =ᵐ[μ] fun ω ↦
        if batchMult (fun j ↦ I j ω) i = 0 then 0
        else (σ i) ^ 2 / (batchMult (fun j ↦ I j ω) i : ℝ) := by
  let c₁ : Fin τ → (Fin τ → Fin m) → ℝ := fun j idx ↦
    if idx j = i then (batchMult idx i : ℝ)⁻¹ else 0
  let c : Fin τ → Fin τ → (Fin τ → Fin m) → ℝ := fun j l idx ↦ c₁ j idx * c₁ l idx
  rw [show (fun ω ↦ (batchMeanObs b (fun j ↦ I j ω) (fun j ↦ ε j ω) i - b i) ^ 2) =
      fun ω ↦ ∑ j : Fin τ, ∑ l : Fin τ, c j l (fun r ↦ I r ω) * (ε j ω * ε l ω) by
    ext ω
    have hlin : batchMeanObs b (fun j ↦ I j ω) (fun j ↦ ε j ω) i - b i =
        ∑ j : Fin τ, c₁ j (fun r ↦ I r ω) * ε j ω := by
      simp only [batchMeanObs_apply, add_sub_cancel_left, Finset.mul_sum, c₁, ite_mul, zero_mul]
      rw [← Finset.sum_filter]
    rw [hlin, sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by dsimp only [c]; ring]
  refine (condExp_batch_double_sum hI_meas hε_memLp hε_var hε_uncorr c).trans
    (Eventually.of_forall fun ω ↦ ?_)
  dsimp only; rw [show ∑ j : Fin τ, c j j (fun r ↦ I r ω) * (σ (I j ω)) ^ 2 =
      ((batchMult (fun r ↦ I r ω) i : ℝ)⁻¹) ^ 2 * (batchMult (fun r ↦ I r ω) i : ℝ) *
        (σ i) ^ 2 by
    simp_rw [show ∀ j : Fin τ, c j j (fun r ↦ I r ω) * (σ (I j ω)) ^ 2 =
        if I j ω = i then ((batchMult (fun r ↦ I r ω) i : ℝ)⁻¹) ^ 2 * (σ i) ^ 2 else 0 from
      fun j ↦ by dsimp only [c, c₁]; split_ifs with h <;> [rw [h]; skip] <;> ring,
      Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, ← batchMult_def,
      nsmul_eq_mul]; ring]
  by_cases hmult : batchMult (fun r ↦ I r ω) i = 0
  · simp [hmult]
  · have hne : (batchMult (fun r ↦ I r ω) i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hmult
    simp only [hmult, ↓reduceIte]; field_simp

/-- Conditional squared norm of the noise direction `d_k^{n}` given the batch indices
(`\label{rem:matvec}`). -/
theorem condExp_aabkNoiseDir_norm_sq {m n τ : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (w σ : Fin m → ℝ) {I : Fin τ → Ω → Fin m} {ε : Fin τ → Ω → ℝ}
    (hI_meas : ∀ j, Measurable (I j)) (hε_memLp : ∀ j, MemLp (ε j) 2 μ)
    (hε_var : ∀ j, μ[fun ω ↦ (ε j ω) ^ 2 |
      MeasurableSpace.comap (fun ω l ↦ I l ω) inferInstance] =ᵐ[μ] fun ω ↦ (σ (I j ω)) ^ 2)
    (hε_uncorr : ∀ j l, j ≠ l → μ[fun ω ↦ ε j ω * ε l ω |
      MeasurableSpace.comap (fun ω r ↦ I r ω) inferInstance] =ᵐ[μ] 0) :
    μ[fun ω ↦ ‖aabkNoiseDir A w (fun j ↦ I j ω) (fun j ↦ ε j ω)‖ ^ 2 |
      MeasurableSpace.comap (fun ω l ↦ I l ω) inferInstance] =ᵐ[μ]
      fun ω ↦ ((τ : ℝ) ^ 2)⁻¹ * ∑ i : Fin m,
        (batchMult (fun j ↦ I j ω) i : ℝ) * (w i) ^ 2 * (σ i) ^ 2 / ‖rowVec A i‖ ^ 2 := by
  let c : Fin τ → Fin τ → (Fin τ → Fin m) → ℝ := fun j l idx ↦ ((τ : ℝ)⁻¹) ^ 2 * (w (idx j) *
    w (idx l) * ⟪rowVec A (idx j), rowVec A (idx l)⟫_ℝ /
      (‖rowVec A (idx j)‖ ^ 2 * ‖rowVec A (idx l)‖ ^ 2))
  rw [show (fun ω ↦ ‖aabkNoiseDir A w (fun j ↦ I j ω) (fun j ↦ ε j ω)‖ ^ 2) =
      fun ω ↦ ∑ j : Fin τ, ∑ l : Fin τ, c j l (fun r ↦ I r ω) * (ε j ω * ε l ω) by
    ext ω; rw [aabkNoiseDir_def, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      mul_pow, ← real_inner_self_eq_norm_sq, sum_inner, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [inner_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ ↦ by
      rw [real_inner_smul_left, real_inner_smul_right]; dsimp only [c]; ring]
  refine (condExp_batch_double_sum hI_meas hε_memLp hε_var hε_uncorr c).trans
    (Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  simp_rw [show ∀ j : Fin τ, c j j (fun r ↦ I r ω) * (σ (I j ω)) ^ 2 =
      ((τ : ℝ) ^ 2)⁻¹ * ((w (I j ω)) ^ 2 * (σ (I j ω)) ^ 2 / ‖rowVec A (I j ω)‖ ^ 2) from
    fun j ↦ by dsimp only [c]; rw [real_inner_self_eq_norm_sq]
               by_cases hrow : ‖rowVec A (I j ω)‖ = 0 <;> [simp [hrow]; field_simp],
    ← Finset.mul_sum]
  congr 1; rw [← Finset.sum_fiberwise_of_maps_to (g := fun j ↦ I j ω) (s := Finset.univ)
    (t := Finset.univ) (fun j _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2], Finset.sum_const,
    ← batchMult_def, nsmul_eq_mul]; ring

end BatchMoments

section AppendixBIdentities

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- Appendix B.2 (`\label{eq:appB-innerprod}`): expected inner product of `d_k` with `xHat - x`. -/
theorem integral_inner_aabkStepDir_sub [IsFiniteMeasure μ] {m n τ : ℕ} (hτ : 0 < τ)
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)} {p w : Fin m → ℝ} {α : ℝ}
    (hcoup : IsCoupling A p w α) {xHat : EuclideanSpace ℝ (Fin n)}
    (hxHat : A.toEuclideanLin xHat = b) (x : EuclideanSpace ℝ (Fin n)) {I : Fin τ → Ω → Fin m}
    {ε : Fin τ → Ω → ℝ} (hI_meas : ∀ j, Measurable (I j))
    (hI_law : ∀ j i, μ.real (I j ⁻¹' {i}) = p i) (hε_int : ∀ j, Integrable (ε j) μ)
    (hε_mean : ∀ j, μ[ε j | MeasurableSpace.comap (fun ω l ↦ I l ω) inferInstance] =ᵐ[μ] 0) :
    ∫ ω, ⟪aabkStepDir A b w x (fun j ↦ I j ω) (fun j ↦ ε j ω), xHat - x⟫_ℝ ∂μ =
      -(α / frobNormSq A) * ‖A.toEuclideanLin x - b‖ ^ 2 := by
  let φ : Fin m → ℝ := fun i ↦ w i * (A.toEuclideanLin x - b) i ^ 2 / ‖rowVec A i‖ ^ 2
  let ψ : Fin m → ℝ := fun i ↦ w i * (A.toEuclideanLin x - b) i / ‖rowVec A i‖ ^ 2
  have hint_term : ∀ j : Fin τ, Integrable (fun ω ↦ ψ (I j ω) * ε j ω) μ := fun j ↦
    integrable_batch_weight_mul hI_meas (fun idx ↦ ψ (idx j)) (hε_int j)
  have hdet : ∀ ω, ⟪aabkStepDir A b w x (fun j ↦ I j ω) (fun j ↦ ε j ω), xHat - x⟫_ℝ =
      -(τ : ℝ)⁻¹ * ∑ j : Fin τ, φ (I j ω) + (τ : ℝ)⁻¹ * ∑ j : Fin τ, ψ (I j ω) * ε j ω :=
    fun ω ↦ inner_aabkStepDir_sub_eq A hxHat w x (fun j ↦ I j ω) (fun j ↦ ε j ω)
  have hterm : ∀ j : Fin τ, ∫ ω, φ (I j ω) ∂μ = ∑ i : Fin m, p i * φ i := fun j ↦ by
    simpa only [smul_eq_mul] using integral_comp_of_law (hI_meas j) (hI_law j) φ
  simp_rw [hdet]
  rw [integral_add
      ((integrable_finsetSum Finset.univ fun j _ ↦
        integrable_discrete_comp (hI_meas j) φ).const_mul _)
      ((integrable_finsetSum Finset.univ fun j _ ↦ hint_term j).const_mul _),
    integral_const_mul, integral_const_mul,
    integral_finsetSum Finset.univ fun j _ ↦ integrable_discrete_comp (hI_meas j) φ,
    integral_finsetSum Finset.univ fun j _ ↦ hint_term j]
  simp_rw [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  rw [Finset.sum_eq_zero fun j _ ↦ integral_batch_weight_mul_eq_zero hI_meas
      (fun idx ↦ ψ (idx j)) (hε_int j) (hε_mean j), mul_zero, add_zero]
  have hτ_ne : (τ : ℝ) ≠ 0 := (Nat.cast_pos.mpr hτ).ne'
  rw [show ∑ i : Fin m, p i * φ i = (α / frobNormSq A) * ‖A.toEuclideanLin x - b‖ ^ 2 by
    rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by dsimp only [φ]; rw [← hcoup.coupling_eq i]; ring]
  field_simp

/-- Appendix B.3: orthogonality in expectation of `d_k^{nf}` and `d_k^{n}`. -/
theorem integral_inner_aabkNoiselessDir_aabkNoiseDir_eq_zero [IsFiniteMeasure μ] {m n τ : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (w : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) {I : Fin τ → Ω → Fin m} {ε : Fin τ → Ω → ℝ}
    (hI_meas : ∀ j, Measurable (I j)) (hε_int : ∀ j, Integrable (ε j) μ)
    (hε_mean : ∀ j, μ[ε j | MeasurableSpace.comap (fun ω l ↦ I l ω) inferInstance] =ᵐ[μ] 0) :
    ∫ ω, ⟪aabkNoiselessDir A b w x (fun j ↦ I j ω),
      aabkNoiseDir A w (fun j ↦ I j ω) (fun j ↦ ε j ω)⟫_ℝ ∂μ = 0 := by
  let ψ : Fin τ → Fin τ → (Fin τ → Fin m) → ℝ := fun j l idx ↦ ((τ : ℝ)⁻¹) ^ 2 *
    (w (idx j) * w (idx l) * ((⟪rowVec A (idx j), x⟫_ℝ - b (idx j)) /
      (‖rowVec A (idx j)‖ ^ 2 * ‖rowVec A (idx l)‖ ^ 2)) * ⟪rowVec A (idx j), rowVec A (idx l)⟫_ℝ)
  have hint_jl : ∀ j l : Fin τ, Integrable (fun ω ↦ ψ j l (fun r ↦ I r ω) * ε l ω) μ :=
    fun j l ↦ integrable_batch_weight_mul hI_meas (ψ j l) (hε_int l)
  have hexp : ∀ ω, ⟪aabkNoiselessDir A b w x (fun j ↦ I j ω),
        aabkNoiseDir A w (fun j ↦ I j ω) (fun j ↦ ε j ω)⟫_ℝ =
      ∑ j : Fin τ, ∑ l : Fin τ, ψ j l (fun r ↦ I r ω) * ε l ω := fun ω ↦ by
    rw [aabkNoiselessDir_def, aabkNoiseDir_def, real_inner_smul_left, real_inner_smul_right,
      sum_inner, ← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [inner_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ ↦ by
      rw [real_inner_smul_left, real_inner_smul_right]; dsimp only [ψ]; ring
  simp_rw [hexp]
  rw [integral_finsetSum Finset.univ fun j _ ↦
    integrable_finsetSum Finset.univ fun l _ ↦ hint_jl j l]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun l _ ↦ hint_jl j l]
  exact Finset.sum_eq_zero fun l _ ↦
    integral_batch_weight_mul_eq_zero hI_meas (ψ j l) (hε_int l) (hε_mean l)

private lemma inner_transpose_mul_self_eq_norm_sq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin m)) :
    ⟪r, (A * Aᵀ).toEuclideanLin r⟫_ℝ = ‖Aᵀ.toEuclideanLin r‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, toEuclideanLin_transpose_apply, inner_sum]
  have hlhs : ⟪r, (A * Aᵀ).toEuclideanLin r⟫_ℝ =
      ∑ i : Fin m, r i * ∑ k : Fin m, ⟪rowVec A i, rowVec A k⟫_ℝ * r k := by
    rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    change ((A * Aᵀ) *ᵥ r.ofLp) i * r i = _
    rw [Matrix.mulVec, dotProduct, mul_comm]
    exact congrArg _ (Finset.sum_congr rfl fun k _ ↦ by rw [inner_rowVec_rowVec])
  rw [hlhs]; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.mul_sum, sum_inner]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm (rowVec A i)]; ring

/-- Appendix B.4 (`\label{eq:appB-bracket}`, `\label{eq:appB-nf-final}`): exact Rayleigh-quotient
formula for `E[‖d_k^{nf}‖^2]` in terms of `aabkMatrix`. -/
theorem integral_aabkNoiselessDir_norm_sq_eq [IsProbabilityMeasure μ] {m n τ : ℕ} (hτ : 0 < τ)
    {A : Matrix (Fin m) (Fin n) ℝ} (b : EuclideanSpace ℝ (Fin m)) {p w : Fin m → ℝ} {α : ℝ}
    (hcoup : IsCoupling A p w α) (x : EuclideanSpace ℝ (Fin n)) {I : Fin τ → Ω → Fin m}
    (hI_meas : ∀ j, Measurable (I j)) (hI_indep : iIndepFun I μ)
    (hI_law : ∀ j i, μ.real (I j ⁻¹' {i}) = p i) :
    ∫ ω, ‖aabkNoiselessDir A b w x (fun j ↦ I j ω)‖ ^ 2 ∂μ = (2 * α / frobNormSq A) *
      ⟪A.toEuclideanLin x - b, (aabkMatrix A w α τ).toEuclideanLin (A.toEuclideanLin x - b)⟫_ℝ := by
  let r : EuclideanSpace ℝ (Fin m) := A.toEuclideanLin x - b
  let g : Fin m → EuclideanSpace ℝ (Fin n) := fun i ↦ (w i * (r i / ‖rowVec A i‖ ^ 2)) • rowVec A i
  have hnf : ∀ ω, aabkNoiselessDir A b w x (fun j ↦ I j ω) = ((τ : ℝ)⁻¹) • ∑ j : Fin τ,
      g (I j ω) := fun ω ↦ by
    rw [aabkNoiselessDir_def]; exact congrArg _ (Finset.sum_congr rfl fun j _ ↦ by
      simp only [g, r, WithLp.ofLp_sub, Pi.sub_apply, inner_rowVec_eq])
  simp_rw [hnf]; rw [integral_average_norm_sq_of_iIndepFun hτ hI_meas hI_indep hI_law g]
  have hsum1 : ∑ i : Fin m, p i * ‖g i‖ ^ 2 = (α / frobNormSq A) * ∑ i : Fin m, w i * r i ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [g]; rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    by_cases hrow : ‖rowVec A i‖ = 0
    · have hc := hcoup.coupling_eq i
      simp only [hrow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, div_zero] at hc
      simp [hrow, ← hc]
    · have hcalc : p i * ((w i * (r i / ‖rowVec A i‖ ^ 2)) ^ 2 * ‖rowVec A i‖ ^ 2) =
          (p i * w i / ‖rowVec A i‖ ^ 2) * (w i * r i ^ 2) := by
        have hrow2 : ‖rowVec A i‖ ^ 2 ≠ 0 := pow_ne_zero 2 hrow; field_simp
      rw [hcalc, hcoup.coupling_eq i]
  have hsum2_vec : ∑ i : Fin m, p i • g i = (α / frobNormSq A) • Aᵀ.toEuclideanLin r := by
    rw [toEuclideanLin_transpose_apply, Finset.smul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [g]; rw [smul_smul, smul_smul]; congr 1
    by_cases hrow : ‖rowVec A i‖ = 0
    · have hc := hcoup.coupling_eq i; simp [hrow] at hc; simp [hrow, ← hc]
    · rw [show p i * (w i * (r i / ‖rowVec A i‖ ^ 2)) =
          (p i * w i / ‖rowVec A i‖ ^ 2) * r i by ring, hcoup.coupling_eq i]
  have hsum2 : ‖∑ i : Fin m, p i • g i‖ ^ 2 =
      (α / frobNormSq A) ^ 2 * ⟪r, (A * Aᵀ).toEuclideanLin r⟫_ℝ := by
    rw [hsum2_vec, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      inner_transpose_mul_self_eq_norm_sq]
  have hdiag_quad : ∑ i : Fin m, w i * r i ^ 2 = ⟪r, (Matrix.diagonal w).toEuclideanLin r⟫_ℝ := by
    rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    change w i * r i ^ 2 = ((Matrix.diagonal w *ᵥ r.ofLp) i) * r i
    simp [Matrix.mulVec_diagonal, sq]; ring
  rw [hsum1, hsum2, hdiag_quad]
  change (τ : ℝ)⁻¹ * (α / frobNormSq A * ⟪r, (Matrix.diagonal w).toEuclideanLin r⟫_ℝ) +
      ((τ : ℝ) - 1) / (τ : ℝ) * ((α / frobNormSq A) ^ 2 * ⟪r, (A * Aᵀ).toEuclideanLin r⟫_ℝ) =
    (2 * α / frobNormSq A) * ⟪r, (aabkMatrix A w α τ).toEuclideanLin r⟫_ℝ
  rw [aabkMatrix_def, map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.smul_apply, inner_add_right, inner_smul_right, inner_smul_right]
  have hτ_ne : (τ : ℝ) ≠ 0 := (Nat.cast_pos.mpr hτ).ne'
  by_cases hfrob : frobNormSq A = 0
  · simp [hfrob]
  · field_simp

/-- Appendix B.4 (`\label{eq:appB-nf-final}`): spectral norm upper bound for `E[‖d_k^{nf}‖^2]`. -/
theorem integral_aabkNoiselessDir_norm_sq_le [IsProbabilityMeasure μ] {m n τ : ℕ} (hτ : 0 < τ)
    {A : Matrix (Fin m) (Fin n) ℝ} (b : EuclideanSpace ℝ (Fin m)) {p w : Fin m → ℝ} {α : ℝ}
    (hcoup : IsCoupling A p w α) (x : EuclideanSpace ℝ (Fin n)) {I : Fin τ → Ω → Fin m}
    (hI_meas : ∀ j, Measurable (I j)) (hI_indep : iIndepFun I μ)
    (hI_law : ∀ j i, μ.real (I j ⁻¹' {i}) = p i) :
    ∫ ω, ‖aabkNoiselessDir A b w x (fun j ↦ I j ω)‖ ^ 2 ∂μ ≤
      (2 * α / frobNormSq A) * specMax (aabkMatrix A w α τ) * ‖A.toEuclideanLin x - b‖ ^ 2 := by
  rw [integral_aabkNoiselessDir_norm_sq_eq hτ b hcoup x hI_meas hI_indep hI_law]
  have hc : 0 ≤ 2 * α / frobNormSq A :=
    div_nonneg (mul_nonneg zero_le_two hcoup.alpha_pos.le) (frobNormSq_nonneg A)
  exact (mul_le_mul_of_nonneg_left (inner_toEuclideanLin_le_specMax_mul_norm_sq
    (aabkMatrix A w α τ) _) hc).trans_eq (by ring)

/-- Appendix B.5 (`\label{eq:appB-noise-final}`): expected squared norm of the noise direction
`E[‖d_k^{n}‖^2] = τ⁻¹ noiseConst p w A σ`. -/
theorem integral_aabkNoiseDir_norm_sq_eq [IsFiniteMeasure μ] {m n τ : ℕ} (hτ : 0 < τ)
    (A : Matrix (Fin m) (Fin n) ℝ) (w : Fin m → ℝ) {p : Fin m → ℝ} (σ : Fin m → ℝ)
    {I : Fin τ → Ω → Fin m} {ε : Fin τ → Ω → ℝ} (hI_meas : ∀ j, Measurable (I j))
    (hI_law : ∀ j i, μ.real (I j ⁻¹' {i}) = p i) (hε_memLp : ∀ j, MemLp (ε j) 2 μ)
    (hε_var : ∀ j, μ[fun ω ↦ (ε j ω) ^ 2 |
      MeasurableSpace.comap (fun ω l ↦ I l ω) inferInstance] =ᵐ[μ] fun ω ↦ (σ (I j ω)) ^ 2)
    (hε_uncorr : ∀ j l, j ≠ l → μ[fun ω ↦ ε j ω * ε l ω |
      MeasurableSpace.comap (fun ω r ↦ I r ω) inferInstance] =ᵐ[μ] 0) :
    ∫ ω, ‖aabkNoiseDir A w (fun j ↦ I j ω) (fun j ↦ ε j ω)‖ ^ 2 ∂μ =
      (τ : ℝ)⁻¹ * noiseConst p w A σ := by
  have hm_le : MeasurableSpace.comap (fun ω l ↦ I l ω) inferInstance ≤ mΩ :=
    (Measurable.of_eval hI_meas).comap_le
  have hce := condExp_aabkNoiseDir_norm_sq A w σ hI_meas hε_memLp hε_var hε_uncorr
  have hmul : ∀ i : Fin m, (fun ω ↦ (batchMult (fun j ↦ I j ω) i : ℝ) * (w i) ^ 2 * (σ i) ^ 2 /
      ‖rowVec A i‖ ^ 2) = fun ω ↦ (batchMult (fun j ↦ I j ω) i : ℝ) *
        ((w i) ^ 2 * (σ i) ^ 2 / ‖rowVec A i‖ ^ 2) := fun _ ↦ funext fun _ ↦ by ring
  rw [← integral_condExp hm_le, integral_congr_ae hce, integral_const_mul,
    integral_finsetSum Finset.univ fun i _ ↦
      by rw [hmul i]; exact (integrable_batchMult hI_meas i).mul_const _]
  have hterm_eq : ∀ i : Fin m, ∫ ω, (batchMult (fun j ↦ I j ω) i : ℝ) *
      (w i) ^ 2 * (σ i) ^ 2 / ‖rowVec A i‖ ^ 2 ∂μ =
      (τ : ℝ) * (p i * (w i) ^ 2 * (σ i) ^ 2 / ‖rowVec A i‖ ^ 2) := fun i ↦ by
    rw [hmul i, integral_mul_const, integral_batchMult_eq hI_meas hI_law i]; ring
  simp_rw [hterm_eq, ← Finset.mul_sum, ← noiseConst_def]
  have hτ_ne : (τ : ℝ) ≠ 0 := (Nat.cast_pos.mpr hτ).ne'
  field_simp

private lemma memLp_aabkNoiselessDir [IsFiniteMeasure μ] {m n τ : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (w : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) {I : Fin τ → Ω → Fin m} (hI_meas : ∀ j, Measurable (I j)) :
    MemLp (fun ω ↦ aabkNoiselessDir A b w x (fun j ↦ I j ω)) 2 μ := by
  obtain ⟨M, hM⟩ := Finite.exists_le (fun idx : Fin τ → Fin m ↦ ‖aabkNoiselessDir A b w x idx‖)
  exact MemLp.of_bound ((Measurable.of_discrete (f := fun idx : Fin τ → Fin m ↦
    aabkNoiselessDir A b w x idx).comp
      (Measurable.of_eval hI_meas)).stronglyMeasurable.aestronglyMeasurable)
    M (Eventually.of_forall fun ω ↦ hM _)

private lemma memLp_aabkNoiseDir {m n τ : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (w : Fin m → ℝ) {I : Fin τ → Ω → Fin m} {ε : Fin τ → Ω → ℝ}
    (hI_meas : ∀ j, Measurable (I j)) (hε_memLp : ∀ j, MemLp (ε j) 2 μ) :
    MemLp (fun ω ↦ aabkNoiseDir A w (fun j ↦ I j ω) (fun j ↦ ε j ω)) 2 μ := by
  let u : Fin m → EuclideanSpace ℝ (Fin n) := fun i ↦ (w i / ‖rowVec A i‖ ^ 2) • rowVec A i
  have hterm : ∀ j : Fin τ, MemLp (fun ω ↦ ε j ω • u (I j ω)) 2 μ := fun j ↦ by
    obtain ⟨M, hM⟩ := Finite.exists_le (fun i : Fin m ↦ ‖u i‖)
    refine (hε_memLp j).norm.of_le_mul ((hε_memLp j).aestronglyMeasurable.smul
        (stronglyMeasurable_discrete_comp (hI_meas j) u).aestronglyMeasurable)
      (Eventually.of_forall fun ω ↦ ?_) (c := max M 0)
    rw [norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg (abs_nonneg _), mul_comm]
    exact mul_le_mul_of_nonneg_right ((hM (I j ω)).trans (le_max_left M 0)) (abs_nonneg _)
  rw [show (fun ω ↦ aabkNoiseDir A w (fun j ↦ I j ω) (fun j ↦ ε j ω)) =
      fun ω ↦ ((τ : ℝ)⁻¹) • ∑ j : Fin τ, ε j ω • u (I j ω) by
    refine funext fun ω ↦ ?_; rw [aabkNoiseDir_def]
    refine congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ ((τ : ℝ)⁻¹) • z)
      (Finset.sum_congr rfl fun j _ ↦ ?_)
    dsimp only [u]; rw [smul_smul]; congr 1; ring]
  exact (memLp_finsetSum Finset.univ fun j _ ↦ hterm j).const_smul (τ : ℝ)⁻¹

/-- Exact expected squared norm of `d_k` for deterministic `x` (`\label{app:lemma-details}`). -/
theorem integral_aabkStepDir_norm_sq_eq [IsProbabilityMeasure μ] {m n τ : ℕ} (hτ : 0 < τ)
    {A : Matrix (Fin m) (Fin n) ℝ} (b : EuclideanSpace ℝ (Fin m)) {p w : Fin m → ℝ}
    (σ : Fin m → ℝ) {α : ℝ} (hcoup : IsCoupling A p w α) (x : EuclideanSpace ℝ (Fin n))
    {I : Fin τ → Ω → Fin m} {ε : Fin τ → Ω → ℝ} (hI_meas : ∀ j, Measurable (I j))
    (hI_indep : iIndepFun I μ) (hI_law : ∀ j i, μ.real (I j ⁻¹' {i}) = p i)
    (hε_memLp : ∀ j, MemLp (ε j) 2 μ)
    (hε_mean : ∀ j, μ[ε j | MeasurableSpace.comap (fun ω l ↦ I l ω) inferInstance] =ᵐ[μ] 0)
    (hε_var : ∀ j, μ[fun ω ↦ (ε j ω) ^ 2 |
      MeasurableSpace.comap (fun ω l ↦ I l ω) inferInstance] =ᵐ[μ] fun ω ↦ (σ (I j ω)) ^ 2)
    (hε_uncorr : ∀ j l, j ≠ l → μ[fun ω ↦ ε j ω * ε l ω |
      MeasurableSpace.comap (fun ω r ↦ I r ω) inferInstance] =ᵐ[μ] 0) :
    ∫ ω, ‖aabkStepDir A b w x (fun j ↦ I j ω) (fun j ↦ ε j ω)‖ ^ 2 ∂μ =
      (2 * α / frobNormSq A) *
          ⟪A.toEuclideanLin x - b, (aabkMatrix A w α τ).toEuclideanLin (A.toEuclideanLin x - b)⟫_ℝ +
        (τ : ℝ)⁻¹ * noiseConst p w A σ := by
  let dnf := fun ω ↦ aabkNoiselessDir A b w x (fun j ↦ I j ω)
  let dn := fun ω ↦ aabkNoiseDir A w (fun j ↦ I j ω) (fun j ↦ ε j ω)
  have hnf_L2 : MemLp dnf 2 μ := memLp_aabkNoiselessDir A b w x hI_meas
  have hn_L2 : MemLp dn 2 μ := memLp_aabkNoiseDir A w hI_meas hε_memLp
  have hnf_int := (memLp_two_iff_integrable_sq_norm hnf_L2.aestronglyMeasurable).mp hnf_L2
  have hn_int := (memLp_two_iff_integrable_sq_norm hn_L2.aestronglyMeasurable).mp hn_L2
  have hcross_int : Integrable (fun ω ↦ 2 * ⟪dnf ω, dn ω⟫_ℝ) μ :=
    ((hnf_L2.norm.integrable_mul hn_L2.norm).mono' (hnf_L2.aestronglyMeasurable.inner
      hn_L2.aestronglyMeasurable) (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _)).const_mul 2
  calc ∫ ω, ‖aabkStepDir A b w x (fun j ↦ I j ω) (fun j ↦ ε j ω)‖ ^ 2 ∂μ
      = ∫ ω, (‖dnf ω‖ ^ 2 - 2 * ⟪dnf ω, dn ω⟫_ℝ) + ‖dn ω‖ ^ 2 ∂μ := by
        congr 1; ext ω; rw [aabkStepDir_eq_sub, norm_sub_sq_real]
    _ = (∫ ω, ‖dnf ω‖ ^ 2 ∂μ - ∫ ω, 2 * ⟪dnf ω, dn ω⟫_ℝ ∂μ) + ∫ ω, ‖dn ω‖ ^ 2 ∂μ := by
        rw [integral_add (f := fun ω ↦ ‖dnf ω‖ ^ 2 - 2 * ⟪dnf ω, dn ω⟫_ℝ)
            (hnf_int.sub hcross_int) hn_int,
          integral_sub (f := fun ω ↦ ‖dnf ω‖ ^ 2) hnf_int hcross_int]
    _ = _ := by
        rw [integral_const_mul, integral_inner_aabkNoiselessDir_aabkNoiseDir_eq_zero A b w x hI_meas
          (fun j ↦ (hε_memLp j).integrable one_le_two) hε_mean, mul_zero, sub_zero,
          integral_aabkNoiselessDir_norm_sq_eq hτ b hcoup x hI_meas hI_indep hI_law,
          integral_aabkNoiseDir_norm_sq_eq hτ A w σ hI_meas hI_law hε_memLp hε_var hε_uncorr]

/-- Upper bound on the expected squared norm of `d_k` for deterministic `x`
(`\label{eq:appB-nf-final}`, `\label{eq:appB-noise-final}`). -/
theorem integral_aabkStepDir_norm_sq_le [IsProbabilityMeasure μ] {m n τ : ℕ} (hτ : 0 < τ)
    {A : Matrix (Fin m) (Fin n) ℝ} (b : EuclideanSpace ℝ (Fin m)) {p w : Fin m → ℝ}
    (σ : Fin m → ℝ) {α : ℝ} (hcoup : IsCoupling A p w α) (x : EuclideanSpace ℝ (Fin n))
    {I : Fin τ → Ω → Fin m} {ε : Fin τ → Ω → ℝ} (hI_meas : ∀ j, Measurable (I j))
    (hI_indep : iIndepFun I μ) (hI_law : ∀ j i, μ.real (I j ⁻¹' {i}) = p i)
    (hε_memLp : ∀ j, MemLp (ε j) 2 μ)
    (hε_mean : ∀ j, μ[ε j | MeasurableSpace.comap (fun ω l ↦ I l ω) inferInstance] =ᵐ[μ] 0)
    (hε_var : ∀ j, μ[fun ω ↦ (ε j ω) ^ 2 |
      MeasurableSpace.comap (fun ω l ↦ I l ω) inferInstance] =ᵐ[μ] fun ω ↦ (σ (I j ω)) ^ 2)
    (hε_uncorr : ∀ j l, j ≠ l → μ[fun ω ↦ ε j ω * ε l ω |
      MeasurableSpace.comap (fun ω r ↦ I r ω) inferInstance] =ᵐ[μ] 0) :
    ∫ ω, ‖aabkStepDir A b w x (fun j ↦ I j ω) (fun j ↦ ε j ω)‖ ^ 2 ∂μ ≤
      (2 * α / frobNormSq A) * specMax (aabkMatrix A w α τ) * ‖A.toEuclideanLin x - b‖ ^ 2 +
        (τ : ℝ)⁻¹ * noiseConst p w A σ := by
  rw [integral_aabkStepDir_norm_sq_eq hτ b σ hcoup x hI_meas hI_indep hI_law hε_memLp hε_mean
    hε_var hε_uncorr]
  have hc : 0 ≤ 2 * α / frobNormSq A :=
    div_nonneg (mul_nonneg zero_le_two hcoup.alpha_pos.le) (frobNormSq_nonneg A)
  have hle : (2 * α / frobNormSq A) *
      ⟪A.toEuclideanLin x - b, (aabkMatrix A w α τ).toEuclideanLin (A.toEuclideanLin x - b)⟫_ℝ ≤
      (2 * α / frobNormSq A) * specMax (aabkMatrix A w α τ) * ‖A.toEuclideanLin x - b‖ ^ 2 :=
    (mul_le_mul_of_nonneg_left
      (inner_toEuclideanLin_le_specMax_mul_norm_sq (aabkMatrix A w α τ) _) hc).trans_eq (by ring)
  linarith

end AppendixBIdentities

/-! ### 3. Independent-Noise Stochastic Model and Lemma `lem:descent` -/

section StochasticDescent

/-- Independent-noise stochastic process model for AABK (`\label{eq:noise-model}`,
`\label{sec:proofs}`): at each iteration `k`, the batch indices `(I k j)_j` are i.i.d. with law
`p`, independent of the past `ℱ k` together with the fresh streaming noise `(ε k j)_j`, and the
noise is conditionally centered, conditionally uncorrelated across draws `j ≠ l`, and has
conditional variance `σ(I k j)^2` given the batch indices. -/
structure AABKStepAssumptions {Ω : Type*} {m₀ : MeasurableSpace Ω} (μ : Measure Ω)
    (ℱ : Filtration ℕ m₀) {m τ : ℕ} (p σ : Fin m → ℝ)
    (I : ℕ → Fin τ → Ω → Fin m) (ε : ℕ → Fin τ → Ω → ℝ) : Prop where
  /-- Each batch index draw at step `k` is `ℱ (k + 1)`-measurable. -/
  hI_meas : ∀ k j, Measurable[ℱ (k + 1)] (I k j)
  /-- Each streaming noise draw at step `k` is `ℱ (k + 1)`-measurable. -/
  hε_meas : ∀ k j, Measurable[ℱ (k + 1)] (ε k j)
  /-- Step-`k` batch-noise pair `(I k, ε k)` is independent of the past σ-algebra `ℱ k`. -/
  hindep_past : ∀ k, Indep
    (MeasurableSpace.comap (fun ω (j : Fin τ) ↦ (I k j ω, ε k j ω)) inferInstance) (ℱ k) μ
  /-- Within step `k`, the `τ` batch index draws `I k j` are mutually independent. -/
  hI_indep : ∀ k, iIndepFun (fun j ω ↦ I k j ω) μ
  /-- Each batch index draw `I k j` has marginal probability mass function `p`. -/
  hI_law : ∀ k j i, μ.real (I k j ⁻¹' {i}) = p i
  /-- Each noise variable `ε k j` is square-integrable. -/
  hε_memLp : ∀ k j, MemLp (ε k j) 2 μ
  /-- Conditional mean of `ε k j` given the step-`k` batch indices vanishes almost surely. -/
  hε_mean : ∀ k j,
    μ[ε k j | MeasurableSpace.comap (fun ω (l : Fin τ) ↦ I k l ω) inferInstance] =ᵐ[μ] 0
  /-- Conditional variance of `ε k j` given step-`k` batch indices is `σ(I k j)^2` a.s. -/
  hε_var : ∀ k j, μ[fun ω ↦ (ε k j ω) ^ 2 |
    MeasurableSpace.comap (fun ω (l : Fin τ) ↦ I k l ω) inferInstance] =ᵐ[μ]
      fun ω ↦ (σ (I k j ω)) ^ 2
  /-- Conditional covariance of distinct noise draws `ε k j`, `ε k l` vanishes a.s. -/
  hε_uncorr : ∀ k j l, j ≠ l → μ[fun ω ↦ ε k j ω * ε k l ω |
    MeasurableSpace.comap (fun ω (r : Fin τ) ↦ I k r ω) inferInstance] =ᵐ[μ] 0

private lemma stronglyMeasurable_aabkStepDir {Ω : Type*} {m' : MeasurableSpace Ω}
    {m n τ : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (w : Fin m → ℝ)
    {x : Ω → EuclideanSpace ℝ (Fin n)} (hx : StronglyMeasurable[m'] x)
    {idx : Fin τ → Ω → Fin m} (hidx : ∀ j, Measurable[m'] (idx j))
    {eps : Fin τ → Ω → ℝ} (heps : ∀ j, Measurable[m'] (eps j)) : StronglyMeasurable[m']
      (fun ω ↦ aabkStepDir A b w (x ω) (fun j ↦ idx j ω) (fun j ↦ eps j ω)) := by
  have hsum : StronglyMeasurable[m'] (fun ω ↦ ∑ j : Fin τ, (w (idx j ω) *
      ((⟪rowVec A (idx j ω), x ω⟫_ℝ - (b (idx j ω) + eps j ω)) / ‖rowVec A (idx j ω)‖ ^ 2)) •
        rowVec A (idx j ω)) := by
    refine Finset.stronglyMeasurable_fun_sum Finset.univ fun j _ ↦ ?_
    have ha := stronglyMeasurable_discrete_comp (hidx j) (rowVec A)
    exact ((stronglyMeasurable_discrete_comp (hidx j) w).mul
      (((continuous_inner.comp_stronglyMeasurable (ha.prodMk hx)).sub
        ((stronglyMeasurable_discrete_comp (hidx j) b).add (heps j).stronglyMeasurable)).div
          (stronglyMeasurable_discrete_comp (hidx j) (fun i ↦ ‖rowVec A i‖ ^ 2)))).smul ha
  simpa only [aabkStepDir_def] using (continuous_const_smul (τ : ℝ)⁻¹).comp_stronglyMeasurable hsum

private lemma memLp_aabkStepDir_of_memLp {Ω : Type*} {m₀ : MeasurableSpace Ω} (μ : Measure Ω)
    [IsFiniteMeasure μ] {m n τ : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (w : Fin m → ℝ) {x : Ω → EuclideanSpace ℝ (Fin n)}
    (hx_memLp : MemLp x 2 μ) {eps : Fin τ → Ω → ℝ} (heps : ∀ j, MemLp (eps j) 2 μ)
    {idx : Fin τ → Ω → Fin m} (hd_meas : AEStronglyMeasurable
      (fun ω ↦ aabkStepDir A b w (x ω) (fun j ↦ idx j ω) (fun j ↦ eps j ω)) μ) :
    MemLp (fun ω ↦ aabkStepDir A b w (x ω) (fun j ↦ idx j ω) (fun j ↦ eps j ω)) 2 μ := by
  set Cw : ℝ := (τ : ℝ)⁻¹ * (∑ i : Fin m, |w i| * ‖rowVec A i‖ / ‖rowVec A i‖ ^ 2)
  set Ca : ℝ := ∑ i : Fin m, ‖rowVec A i‖; set Cb : ℝ := ∑ i : Fin m, |b i|
  let g : Ω → ℝ := fun ω ↦ Cw * ((τ : ℝ) * (Ca * ‖x ω‖ + Cb) + ∑ j : Fin τ, |eps j ω|)
  have hg_memLp : MemLp g 2 μ := (((hx_memLp.norm.const_mul Ca).add (memLp_const Cb)).const_mul
    (τ : ℝ)).add (memLp_finsetSum Finset.univ fun j _ ↦ (heps j).norm) |>.const_mul Cw
  refine hg_memLp.of_le_mul hd_meas (Eventually.of_forall fun ω ↦ ?_) (c := 1)
  change ‖aabkStepDir A b w (x ω) (fun j ↦ idx j ω) (fun j ↦ eps j ω)‖ ≤ 1 * ‖g ω‖
  rw [one_mul, Real.norm_of_nonneg (by
    have hCw : 0 ≤ Cw := by positivity
    have hCa : 0 ≤ Ca := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    have hCb : 0 ≤ Cb := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hs : 0 ≤ ∑ j : Fin τ, |eps j ω| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    positivity)]
  exact aabkStepDir_norm_le A b w (x ω) (fun j ↦ idx j ω) (fun j ↦ eps j ω)

private lemma condExp_map_comap_ae_eq {Ω β γ : Type*} {mΩ : MeasurableSpace Ω}
    [mβ : MeasurableSpace β] [mγ : MeasurableSpace γ] {μ : Measure Ω} [IsFiniteMeasure μ]
    {Y : Ω → β} (hY : Measurable Y) {g : β → γ} (hg : Measurable g) {φ ψ : β → ℝ}
    (hφ_meas : Measurable φ) (hφ_int : Integrable (φ ∘ Y) μ) (hψ_meas : Measurable[mγ.comap g] ψ)
    (hψ_int : Integrable (ψ ∘ Y) μ) (heq : μ[φ ∘ Y | (mγ.comap (g ∘ Y))] =ᵐ[μ] ψ ∘ Y) :
    (μ.map Y)[φ | mγ.comap g] =ᵐ[μ.map Y] ψ := by
  have hm' : mγ.comap g ≤ mβ := hg.comap_le
  have hφ_aesm : AEStronglyMeasurable φ (μ.map Y) := hφ_meas.stronglyMeasurable.aestronglyMeasurable
  have hψ_aesm : AEStronglyMeasurable ψ (μ.map Y) :=
    (hψ_meas.mono hm' le_rfl).stronglyMeasurable.aestronglyMeasurable
  have hφ_map : Integrable φ (μ.map Y) :=
    (integrable_map_measure hφ_aesm hY.aemeasurable).mpr hφ_int
  have hψ_map : Integrable ψ (μ.map Y) :=
    (integrable_map_measure hψ_aesm hY.aemeasurable).mpr hψ_int
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm' hφ_map (fun s _ _ ↦ hψ_map.integrableOn)
    (fun s hs _ ↦ ?_) (Measurable.stronglyMeasurable (mα := mγ.comap g)
      hψ_meas).aestronglyMeasurable).symm
  rw [setIntegral_map (hm' s hs) hψ_aesm hY.aemeasurable,
    setIntegral_map (hm' s hs) hφ_aesm hY.aemeasurable]
  have hs_comap : MeasurableSet[mγ.comap (g ∘ Y)] (Y ⁻¹' s) := by
    rw [← MeasurableSpace.comap_comp]; exact ⟨s, hs, rfl⟩
  have hcomap_le : mγ.comap (g ∘ Y) ≤ mΩ := (hg.comp hY).comap_le
  calc ∫ ω in Y ⁻¹' s, ψ (Y ω) ∂μ
      = ∫ ω in Y ⁻¹' s, μ[φ ∘ Y | mγ.comap (g ∘ Y)] ω ∂μ :=
        setIntegral_congr_ae (hcomap_le _ hs_comap) (heq.symm.mono fun ω hω _ ↦ hω)
    _ = ∫ ω in Y ⁻¹' s, φ (Y ω) ∂μ := setIntegral_condExp hcomap_le hφ_int hs_comap

private lemma continuous_aabkStepDir {m n τ : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (w : Fin m → ℝ) :
    Continuous (fun q : EuclideanSpace ℝ (Fin n) × (Fin τ → Fin m × ℝ) ↦
      aabkStepDir A b w q.1 (fun j ↦ (q.2 j).1) (fun j ↦ (q.2 j).2)) := by
  rw [show (fun q : EuclideanSpace ℝ (Fin n) × (Fin τ → Fin m × ℝ) ↦
        aabkStepDir A b w q.1 (fun j ↦ (q.2 j).1) (fun j ↦ (q.2 j).2)) =
      fun q ↦ ((τ : ℝ)⁻¹) • ∑ j : Fin τ,
        (w (q.2 j).1 * ((⟪rowVec A (q.2 j).1, q.1⟫_ℝ - (b (q.2 j).1 + (q.2 j).2)) *
          (‖rowVec A (q.2 j).1‖ ^ 2)⁻¹)) • rowVec A (q.2 j).1 by
    ext q l; simp only [aabkStepDir_def, div_eq_mul_inv]]
  refine (continuous_finsetSum Finset.univ fun j _ ↦ ?_).const_smul (τ : ℝ)⁻¹
  have hidx := continuous_fst.comp ((continuous_apply j).comp
    (continuous_snd : Continuous (fun q : EuclideanSpace ℝ (Fin n) × (Fin τ → Fin m × ℝ) ↦ q.2)))
  have heps := continuous_snd.comp ((continuous_apply j).comp
    (continuous_snd : Continuous (fun q : EuclideanSpace ℝ (Fin n) × (Fin τ → Fin m × ℝ) ↦ q.2)))
  exact ((continuous_of_discreteTopology.comp hidx).mul
    ((((continuous_of_discreteTopology (f := rowVec A)).comp hidx).inner continuous_fst |>.sub
      ((continuous_of_discreteTopology.comp hidx).add heps)).mul
        ((continuous_of_discreteTopology (f := fun i ↦ (‖rowVec A i‖ ^ 2)⁻¹)).comp hidx))).smul
    ((continuous_of_discreteTopology (f := rowVec A)).comp hidx)

section DescentTheorems

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m₀} {m n τ : ℕ}
  {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)} {p w σ : Fin m → ℝ}
  {f : EuclideanSpace ℝ (Fin n) → ℝ} {x₀Star : EuclideanSpace ℝ (Fin n)}
  {I : ℕ → Fin τ → Ω → Fin m} {ε : ℕ → Fin τ → Ω → ℝ} {η : ℕ → ℝ}

/-- Adaptedness (`StronglyMeasurable[ℱ k]`) of the dual AABK iterate `x_k^*`. -/
theorem stronglyMeasurable_aabkDualIter (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (w : Fin m → ℝ) (hf : StrongConvexOn Set.univ 1 f)
    (x₀Star : EuclideanSpace ℝ (Fin n)) (hstep : AABKStepAssumptions μ ℱ p σ I ε)
    (η : ℕ → ℝ) (k : ℕ) : StronglyMeasurable[ℱ k]
      (fun ω ↦ aabkDualIter A b w f x₀Star (fun t j ↦ I t j ω) (fun t j ↦ ε t j ω) η k) := by
  have hgrad_cont := (hasLipschitzGrad_fConj zero_lt_one hf
    (continuous_of_strongConvexOn_univ zero_le_one hf)).continuous_grad
  induction k with
  | zero => exact stronglyMeasurable_const
  | succ k ih =>
    have ih_succ := ih.mono (ℱ.mono (Nat.le_succ k))
    have hd_succ := stronglyMeasurable_aabkStepDir A b w
      (hgrad_cont.comp_stronglyMeasurable ih_succ) (hstep.hI_meas k) (hstep.hε_meas k)
    simpa only [aabkDualIter_succ, aabkPrimalIter_def, Nat.succ_eq_add_one] using
      continuous_sub.comp_stronglyMeasurable
        (ih_succ.prodMk ((continuous_const_smul (η k)).comp_stronglyMeasurable hd_succ))

/-- Adaptedness (`StronglyMeasurable[ℱ k]`) of the primal AABK iterate `x_k`. -/
theorem stronglyMeasurable_aabkPrimalIter (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (w : Fin m → ℝ) (hf : StrongConvexOn Set.univ 1 f)
    (x₀Star : EuclideanSpace ℝ (Fin n)) (hstep : AABKStepAssumptions μ ℱ p σ I ε)
    (η : ℕ → ℝ) (k : ℕ) : StronglyMeasurable[ℱ k]
      (fun ω ↦ aabkPrimalIter A b w f x₀Star (fun t j ↦ I t j ω) (fun t j ↦ ε t j ω) η k) :=
  ((hasLipschitzGrad_fConj zero_lt_one hf
    (continuous_of_strongConvexOn_univ zero_le_one hf)).continuous_grad).comp_stronglyMeasurable
    (stronglyMeasurable_aabkDualIter A b w hf x₀Star hstep η k)

/-- Square-integrability (`MemLp ... 2 μ`) of the primal AABK iterate `x_k`. -/
theorem memLp_aabkPrimalIter [IsFiniteMeasure μ] (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (w : Fin m → ℝ) (hf : StrongConvexOn Set.univ 1 f)
    (x₀Star : EuclideanSpace ℝ (Fin n)) (hstep : AABKStepAssumptions μ ℱ p σ I ε)
    (η : ℕ → ℝ) (k : ℕ) : MemLp (fun ω ↦
      aabkPrimalIter A b w f x₀Star (fun t j ↦ I t j ω) (fun t j ↦ ε t j ω) η k) 2 μ := by
  have hlip := hasLipschitzGrad_fConj zero_lt_one hf
    (continuous_of_strongConvexOn_univ zero_le_one hf)
  let xStar : ℕ → Ω → EuclideanSpace ℝ (Fin n) := fun k ω ↦
    aabkDualIter A b w f x₀Star (fun t j ↦ I t j ω) (fun t j ↦ ε t j ω) η k
  let x : ℕ → Ω → EuclideanSpace ℝ (Fin n) := fun k ω ↦
    aabkPrimalIter A b w f x₀Star (fun t j ↦ I t j ω) (fun t j ↦ ε t j ω) η k
  change MemLp (x k) 2 μ; induction k with
  | zero => simp only [x, aabkPrimalIter_zero]; exact memLp_const _
  | succ k ih =>
    let d_k : Ω → EuclideanSpace ℝ (Fin n) := fun ω ↦
      aabkStepDir A b w (x k ω) (fun j ↦ I k j ω) (fun j ↦ ε k j ω)
    have hd_sm : StronglyMeasurable d_k := (stronglyMeasurable_aabkStepDir A b w
      ((stronglyMeasurable_aabkPrimalIter A b w hf x₀Star hstep η k).mono
        (ℱ.mono (Nat.le_succ k))) (hstep.hI_meas k) (hstep.hε_meas k)).mono (ℱ.le (k + 1))
    have hd_memLp := memLp_aabkStepDir_of_memLp μ A b w ih (hstep.hε_memLp k)
      hd_sm.aestronglyMeasurable
    refine (ih.norm.add (hd_memLp.norm.const_mul |η k|)).of_le_mul
      ((stronglyMeasurable_aabkPrimalIter A b w hf x₀Star hstep η (k + 1)).mono
        (ℱ.le (k + 1))).aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_) (c := 1)
    change ‖x (k + 1) ω‖ ≤ 1 * ‖‖x k ω‖ + |η k| * ‖d_k ω‖‖
    rw [one_mul, Real.norm_of_nonneg (add_nonneg (norm_nonneg _)
      (mul_nonneg (abs_nonneg _) (norm_nonneg _)))]
    have hdiff := hlip.lipschitz (xStar (k + 1) ω) (xStar k ω)
    change ‖x (k + 1) ω - x k ω‖ ≤ 1 / 1 * ‖xStar (k + 1) ω - xStar k ω‖ at hdiff
    rw [show xStar (k + 1) ω - xStar k ω = -(η k • d_k ω) from by
      simp only [xStar, aabkDualIter_succ, x, d_k]; abel,
      norm_neg, norm_smul, Real.norm_eq_abs, one_div, inv_one, one_mul] at hdiff
    calc ‖x (k + 1) ω‖ = ‖x k ω + (x (k + 1) ω - x k ω)‖ := by congr 1; abel
      _ ≤ ‖x k ω‖ + ‖x (k + 1) ω - x k ω‖ := norm_add_le _ _
      _ ≤ ‖x k ω‖ + |η k| * ‖d_k ω‖ := by gcongr

/-- Integrability of the Bregman distance along the AABK iterates for every `k`. -/
theorem integrable_bregmanDist_aabkIter [IsFiniteMeasure μ] (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (w : Fin m → ℝ) (hf : StrongConvexOn Set.univ 1 f)
    (x₀Star xHat : EuclideanSpace ℝ (Fin n)) (hstep : AABKStepAssumptions μ ℱ p σ I ε)
    (η : ℕ → ℝ) (k : ℕ) : Integrable (fun ω ↦ bregmanDist f
      (aabkDualIter A b w f x₀Star (fun t j ↦ I t j ω) (fun t j ↦ ε t j ω) η k)
      (aabkPrimalIter A b w f x₀Star (fun t j ↦ I t j ω) (fun t j ↦ ε t j ω) η k) xHat) μ := by
  have hf_cont : Continuous f := continuous_of_strongConvexOn_univ zero_le_one hf
  let xStar : ℕ → Ω → EuclideanSpace ℝ (Fin n) := fun k ω ↦
    aabkDualIter A b w f x₀Star (fun t j ↦ I t j ω) (fun t j ↦ ε t j ω) η k
  let x : ℕ → Ω → EuclideanSpace ℝ (Fin n) := fun k ω ↦
    aabkPrimalIter A b w f x₀Star (fun t j ↦ I t j ω) (fun t j ↦ ε t j ω) η k
  change Integrable (fun ω ↦ bregmanDist f (xStar k ω) (x k ω) xHat) μ; induction k with
  | zero => simp only [xStar, x, aabkDualIter_zero, aabkPrimalIter_zero]; exact integrable_const _
  | succ k ih =>
    have hx_sm := (stronglyMeasurable_aabkPrimalIter A b w hf x₀Star hstep η (k + 1)).mono
      (ℱ.le (k + 1))
    have hD_sm : StronglyMeasurable
        (fun ω ↦ bregmanDist f (xStar (k + 1) ω) (x (k + 1) ω) xHat) := by
      simp_rw [bregmanDist_def]
      exact (stronglyMeasurable_const.sub (hf_cont.comp_stronglyMeasurable hx_sm)).sub
        (continuous_inner.comp_stronglyMeasurable (((stronglyMeasurable_aabkDualIter A b w hf
          x₀Star hstep η (k + 1)).mono (ℱ.le (k + 1))).prodMk (stronglyMeasurable_const.sub hx_sm)))
    have hx_memLp := memLp_aabkPrimalIter A b w hf x₀Star hstep η k
    let d : Ω → EuclideanSpace ℝ (Fin n) := fun ω ↦
      aabkStepDir A b w (x k ω) (fun j ↦ I k j ω) (fun j ↦ ε k j ω)
    have hd_sm : StronglyMeasurable d := (stronglyMeasurable_aabkStepDir A b w
      ((stronglyMeasurable_aabkPrimalIter A b w hf x₀Star hstep η k).mono (ℱ.mono (Nat.le_succ k)))
      (hstep.hI_meas k) (hstep.hε_meas k)).mono (ℱ.le (k + 1))
    have hd_memLp := memLp_aabkStepDir_of_memLp μ A b w hx_memLp (hstep.hε_memLp k)
      hd_sm.aestronglyMeasurable
    have hres_memLp := (memLp_const xHat).sub hx_memLp
    have hin_int : Integrable (fun ω ↦ ⟪d ω, xHat - x k ω⟫_ℝ) μ :=
      (hd_memLp.norm.integrable_mul hres_memLp.norm).mono'
        (hd_sm.aestronglyMeasurable.inner hres_memLp.aestronglyMeasurable)
        (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _)
    refine ((ih.add (hin_int.const_mul (η k))).add (((memLp_two_iff_integrable_sq_norm
      hd_memLp.aestronglyMeasurable).mp hd_memLp).const_mul (η k ^ 2 / 2))).mono_nonneg
      hD_sm.aestronglyMeasurable (Eventually.of_forall fun ω ↦ bregmanDist_nonneg
        (aabkDualIter_mem_subdiff A b w hf x₀Star _ _ η (k + 1)) xHat)
      (Eventually.of_forall fun ω ↦ bregmanDist_oneStep_le hf hf_cont rfl
        (aabkDualIter_succ _ _ _ _ _ _ _ _ _) (aabkPrimalIter_succ _ _ _ _ _ _ _ _ _))

/-- Conditional form of Lemma `lem:descent` (`\label{lem:descent}`, Section 4.2, Appendix B.6):
for any spectral upper bound `U ≥ σ_{\max}(T)` and admissible step size `0 ≤ η k ≤ 1 / U`,
with dual initialization `x_0^* ∈ \mathcal{R}(A^\top)`,
`E[D_f^{x_{k+1}^*}(x_{k+1}, xHat) | ℱ k] ≤ (1 - γ α η_k (1 - η_k U)) D_f^{x_k^*}(x_k, xHat) +
(η_k^2 / (2 τ)) C_noise` almost surely, where `γ = θ / ‖A‖_F^2`. -/
theorem condExp_bregmanDist_aabkIter_succ_le [IsProbabilityMeasure μ] (hτ : 0 < τ)
    {α θ U : ℝ} (hcoup : IsCoupling A p w α) (hf : StrongConvexOn Set.univ 1 f)
    {xHat : EuclideanSpace ℝ (Fin n)} (hxHat : A.toEuclideanLin xHat = b)
    (heb : HasBregmanErrorBound A b f xHat θ)
    (hx₀Star : x₀Star ∈ LinearMap.range Aᵀ.toEuclideanLin)
    (hstep : AABKStepAssumptions μ ℱ p σ I ε) (k : ℕ)
    (hU : specMax (aabkMatrix A w α τ) ≤ U) (hη_nn : 0 ≤ η k) (hη_le : η k ≤ 1 / U) :
    μ[fun ω ↦ bregmanDist f
      (aabkDualIter A b w f x₀Star (fun t j ↦ I t j ω) (fun t j ↦ ε t j ω) η (k + 1))
      (aabkPrimalIter A b w f x₀Star (fun t j ↦ I t j ω) (fun t j ↦ ε t j ω) η (k + 1))
      xHat | ℱ k] ≤ᵐ[μ]
      fun ω ↦ (1 - (θ / frobNormSq A) * α * η k * (1 - η k * U)) *
        bregmanDist f
          (aabkDualIter A b w f x₀Star (fun t j ↦ I t j ω) (fun t j ↦ ε t j ω) η k)
          (aabkPrimalIter A b w f x₀Star (fun t j ↦ I t j ω) (fun t j ↦ ε t j ω) η k) xHat +
        (η k ^ 2 / (2 * (τ : ℝ))) * noiseConst p w A σ := by
  have hf_cont : Continuous f := continuous_of_strongConvexOn_univ zero_le_one hf
  let X : Ω → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) := fun ω ↦
    (aabkDualIter A b w f x₀Star (fun t j ↦ I t j ω) (fun t j ↦ ε t j ω) η k,
      aabkPrimalIter A b w f x₀Star (fun t j ↦ I t j ω) (fun t j ↦ ε t j ω) η k)
  let Y : Ω → (Fin τ → Fin m × ℝ) := fun ω j ↦ (I k j ω, ε k j ω)
  have hX_meas : Measurable[ℱ k] X :=
    (stronglyMeasurable_aabkDualIter A b w hf x₀Star hstep η k).measurable.prodMk
      (stronglyMeasurable_aabkPrimalIter A b w hf x₀Star hstep η k).measurable
  have hY_meas : Measurable Y := Measurable.of_eval fun j ↦
    ((hstep.hI_meas k j).mono (ℱ.le (k + 1)) le_rfl).prodMk
      ((hstep.hε_meas k j).mono (ℱ.le (k + 1)) le_rfl)
  let x₁Star : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) × (Fin τ → Fin m × ℝ) →
      EuclideanSpace ℝ (Fin n) := fun q ↦
    q.1.1 - η k • aabkStepDir A b w q.1.2 (fun j ↦ (q.2 j).1) (fun j ↦ (q.2 j).2)
  let F : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) × (Fin τ → Fin m × ℝ) → ℝ :=
    fun q ↦ bregmanDist f (x₁Star q) (gradient (fConj f) (x₁Star q)) xHat
  have hF_cont : Continuous F := by
    have hx₁Star_cont : Continuous x₁Star := continuous_fst.fst.sub
      (((continuous_aabkStepDir A b w).comp (continuous_fst.snd.prodMk continuous_snd)).const_smul
        (η k))
    have hx₁_cont := (hasLipschitzGrad_fConj zero_lt_one hf hf_cont).continuous_grad.comp
      hx₁Star_cont
    rw [show F = fun q ↦ f xHat - f (gradient (fConj f) (x₁Star q)) -
        ⟪x₁Star q, xHat - gradient (fConj f) (x₁Star q)⟫_ℝ from funext fun _ ↦ rfl]
    exact (continuous_const.sub (hf_cont.comp hx₁_cont)).sub
      (hx₁Star_cont.inner (continuous_const.sub hx₁_cont))
  have hint_F : Integrable (fun ω ↦ F (X ω, Y ω)) μ := by
    simpa only [F, X, Y, aabkDualIter_succ, aabkPrimalIter_succ] using
      integrable_bregmanDist_aabkIter A b w hf x₀Star xHat hstep η (k + 1)
  have hce := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
    (ℱ.le k) hX_meas hY_meas (hstep.hindep_past k) hF_cont.stronglyMeasurable hint_F
  let ν : Measure (Fin τ → Fin m × ℝ) := μ.map Y
  have hν : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hY_meas.aemeasurable).mpr inferInstance
  let I' : Fin τ → (Fin τ → Fin m × ℝ) → Fin m := fun j y ↦ (y j).1
  let ε' : Fin τ → (Fin τ → Fin m × ℝ) → ℝ := fun j y ↦ (y j).2
  let gI : (Fin τ → Fin m × ℝ) → (Fin τ → Fin m) := fun y l ↦ I' l y
  have hI'_meas : ∀ j, Measurable (I' j) := fun j ↦ measurable_fst.comp (measurable_pi_apply j)
  have hε'_meas : ∀ j, Measurable (ε' j) := fun j ↦ measurable_snd.comp (measurable_pi_apply j)
  have hgI : Measurable gI := Measurable.of_eval hI'_meas
  have hI'_indep : iIndepFun I' ν := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro S sets hsets
    rw [Measure.map_apply hY_meas
        (Finset.measurableSet_biInter S fun j hj ↦ hI'_meas j (hsets j hj)),
      show Y ⁻¹' (⋂ j ∈ S, I' j ⁻¹' sets j) = ⋂ j ∈ S, I k j ⁻¹' sets j by ext; simp [I', Y],
      (iIndepFun_iff_measure_inter_preimage_eq_mul.mp (hstep.hI_indep k)) S hsets]
    exact Finset.prod_congr rfl fun j hj ↦
      (Measure.map_apply hY_meas (hI'_meas j (hsets j hj))).symm
  have hI'_law : ∀ j i, ν.real (I' j ⁻¹' {i}) = p i := fun j i ↦ by
    rw [measureReal_def, Measure.map_apply hY_meas (hI'_meas j (measurableSet_singleton i))]
    exact hstep.hI_law k j i
  have hε'_memLp : ∀ j, MemLp (ε' j) 2 ν := fun j ↦
    (memLp_map_measure_iff (hε'_meas j).stronglyMeasurable.aestronglyMeasurable
      hY_meas.aemeasurable).mpr (hstep.hε_memLp k j)
  have hε'_mean : ∀ j, ν[ε' j | MeasurableSpace.comap gI inferInstance] =ᵐ[ν] 0 := fun j ↦
    condExp_map_comap_ae_eq hY_meas hgI (hε'_meas j)
      ((hstep.hε_memLp k j).integrable one_le_two) measurable_const (integrable_const 0)
      (hstep.hε_mean k j)
  have hε'_var : ∀ j, ν[fun y ↦ (ε' j y) ^ 2 | MeasurableSpace.comap gI inferInstance] =ᵐ[ν]
      fun y ↦ (σ (I' j y)) ^ 2 := fun j ↦
    condExp_map_comap_ae_eq hY_meas hgI ((hε'_meas j).pow_const 2)
      (hstep.hε_memLp k j).integrable_sq ((Measurable.of_discrete (f := fun i ↦ (σ i) ^ 2)).comp
        ((measurable_pi_apply j).comp (comap_measurable gI)))
      (integrable_discrete_comp ((hstep.hI_meas k j).mono (ℱ.le (k + 1)) le_rfl)
        (fun i ↦ (σ i) ^ 2)) (hstep.hε_var k j)
  have hε'_uncorr : ∀ j l, j ≠ l →
      ν[fun y ↦ ε' j y * ε' l y | MeasurableSpace.comap gI inferInstance] =ᵐ[ν] 0 := fun j l hjl ↦
    condExp_map_comap_ae_eq hY_meas hgI ((hε'_meas j).mul (hε'_meas l))
      ((hstep.hε_memLp k j).integrable_mul (hstep.hε_memLp k l)) measurable_const
      (integrable_const 0) (hstep.hε_uncorr k j l hjl)
  have hle_pt : ∀ ω : Ω, ∫ y, F (X ω, y) ∂ν ≤
      (1 - (θ / frobNormSq A) * α * η k * (1 - η k * U)) * bregmanDist f (X ω).1 (X ω).2 xHat +
        (η k ^ 2 / (2 * (τ : ℝ))) * noiseConst p w A σ := fun ω ↦ by
    let d_y : (Fin τ → Fin m × ℝ) → EuclideanSpace ℝ (Fin n) := fun y ↦
      aabkStepDir A b w (X ω).2 (fun j ↦ I' j y) (fun j ↦ ε' j y)
    have hd_memLp := memLp_aabkStepDir_of_memLp ν A b w (memLp_const (X ω).2) hε'_memLp
      (stronglyMeasurable_aabkStepDir A b w stronglyMeasurable_const
        hI'_meas hε'_meas).aestronglyMeasurable
    have hin_int : Integrable (fun y ↦ ⟪d_y y, xHat - (X ω).2⟫_ℝ) ν :=
      (hd_memLp.inner_const (xHat - (X ω).2)).integrable one_le_two
    have hnorm_int : Integrable (fun y ↦ ‖d_y y‖ ^ 2) ν :=
      (memLp_two_iff_integrable_sq_norm hd_memLp.aestronglyMeasurable).mp hd_memLp
    have hrhs_int : Integrable (fun y ↦ bregmanDist f (X ω).1 (X ω).2 xHat +
        η k * ⟪d_y y, xHat - (X ω).2⟫_ℝ + (η k ^ 2 / 2) * ‖d_y y‖ ^ 2) ν :=
      ((integrable_const _).add (hin_int.const_mul _)).add (hnorm_int.const_mul _)
    have hF_le : ∀ y, F (X ω, y) ≤ bregmanDist f (X ω).1 (X ω).2 xHat +
        η k * ⟪d_y y, xHat - (X ω).2⟫_ℝ + (η k ^ 2 / 2) * ‖d_y y‖ ^ 2 := fun _ ↦
      bregmanDist_oneStep_le hf hf_cont rfl rfl rfl
    have hF_int : Integrable (fun y ↦ F (X ω, y)) ν := hrhs_int.mono_nonneg
      (hF_cont.stronglyMeasurable.comp_measurable
        (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (Eventually.of_forall fun _ ↦ bregmanDist_nonneg
        (gradient_fConj_mem_subdiff zero_lt_one hf hf_cont _) xHat) (Eventually.of_forall hF_le)
    have hint_le : ∫ y, F (X ω, y) ∂ν ≤ bregmanDist f (X ω).1 (X ω).2 xHat +
        η k * ∫ y, ⟪d_y y, xHat - (X ω).2⟫_ℝ ∂ν + (η k ^ 2 / 2) * ∫ y, ‖d_y y‖ ^ 2 ∂ν :=
      (integral_mono hF_int hrhs_int hF_le).trans_eq (by
        rw [integral_add (f := fun y ↦ bregmanDist f (X ω).1 (X ω).2 xHat +
              η k * ⟪d_y y, xHat - (X ω).2⟫_ℝ) ((integrable_const _).add (hin_int.const_mul _))
              (hnorm_int.const_mul _), integral_add (f := fun _ ↦ bregmanDist f (X ω).1 (X ω).2
              xHat) (integrable_const _) (hin_int.const_mul _),
          integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul])
    have hin_eq := integral_inner_aabkStepDir_sub hτ hcoup hxHat (X ω).2 hI'_meas hI'_law
      (fun j ↦ (hε'_memLp j).integrable one_le_two) hε'_mean
    have hnorm_le := integral_aabkStepDir_norm_sq_le hτ b σ hcoup (X ω).2 hI'_meas hI'_indep
      hI'_law hε'_memLp hε'_mean hε'_var hε'_uncorr
    have hc : 0 ≤ 2 * α / frobNormSq A :=
      div_nonneg (mul_nonneg zero_le_two hcoup.alpha_pos.le) (frobNormSq_nonneg A)
    have hU_nn : 0 ≤ U := (specMax_nonneg _).trans hU
    have h1m_nn : 0 ≤ 1 - η k * U := by
      rcases hU_nn.eq_or_lt with rfl | hU_pos
      · simp [le_antisymm (by simpa using hη_le) hη_nn]
      · linarith [(mul_le_mul_of_nonneg_right hη_le hU_nn).trans_eq (one_div_mul_cancel hU_pos.ne')]
    have hcoeff_nn : 0 ≤ (α * η k / frobNormSq A) * (1 - η k * U) :=
      mul_nonneg (div_nonneg (mul_nonneg hcoup.alpha_pos.le hη_nn) (frobNormSq_nonneg A)) h1m_nn
    have hmul_eb := mul_le_mul_of_nonneg_left (heb.bound (aabkDualIter_mem_subdiff A b w hf x₀Star
      (fun t j ↦ I t j ω) (fun t j ↦ ε t j ω) η k) (aabkDualIter_mem_range_transpose A b w f
      hx₀Star (fun t j ↦ I t j ω) (fun t j ↦ ε t j ω) η k)) hcoeff_nn
    calc ∫ y, F (X ω, y) ∂ν
        ≤ bregmanDist f (X ω).1 (X ω).2 xHat +
            η k * (-(α / frobNormSq A) * ‖A.toEuclideanLin (X ω).2 - b‖ ^ 2) +
            (η k ^ 2 / 2) * ∫ y, ‖d_y y‖ ^ 2 ∂ν := by rw [← hin_eq]; exact hint_le
      _ ≤ bregmanDist f (X ω).1 (X ω).2 xHat +
            η k * (-(α / frobNormSq A) * ‖A.toEuclideanLin (X ω).2 - b‖ ^ 2) +
            (η k ^ 2 / 2) * ((2 * α / frobNormSq A) * U * ‖A.toEuclideanLin (X ω).2 - b‖ ^ 2 +
              (τ : ℝ)⁻¹ * noiseConst p w A σ) := by
            have hnorm_le_U : ∫ y, ‖d_y y‖ ^ 2 ∂ν ≤ (2 * α / frobNormSq A) * U *
                ‖A.toEuclideanLin (X ω).2 - b‖ ^ 2 + (τ : ℝ)⁻¹ * noiseConst p w A σ :=
              hnorm_le.trans (by gcongr)
            gcongr
      _ = bregmanDist f (X ω).1 (X ω).2 xHat -
            ((α * η k / frobNormSq A) * (1 - η k * U)) * ‖A.toEuclideanLin (X ω).2 - b‖ ^ 2 +
            (η k ^ 2 / (2 * (τ : ℝ))) * noiseConst p w A σ := by ring
      _ ≤ bregmanDist f (X ω).1 (X ω).2 xHat - ((α * η k / frobNormSq A) * (1 - η k * U)) *
            (θ * bregmanDist f (X ω).1 (X ω).2 xHat) +
            (η k ^ 2 / (2 * (τ : ℝ))) * noiseConst p w A σ := by
            change _ * (θ * bregmanDist f (X ω).1 (X ω).2 xHat) ≤ _ at hmul_eb; gcongr
      _ = _ := by ring
  exact (by simpa only [F, X, Y, aabkDualIter_succ, aabkPrimalIter_succ] using hce :
    μ[fun ω ↦ bregmanDist f
      (aabkDualIter A b w f x₀Star (fun t j ↦ I t j ω) (fun t j ↦ ε t j ω) η (k + 1))
      (aabkPrimalIter A b w f x₀Star (fun t j ↦ I t j ω) (fun t j ↦ ε t j ω) η (k + 1))
      xHat | ℱ k] =ᵐ[μ] fun ω ↦ ∫ y, F (X ω, y) ∂ν).trans_le (Eventually.of_forall hle_pt)

/-- Conditional form of Lemma `lem:descent` specialized to `U = σ_{\max}(T)`. -/
theorem condExp_bregmanDist_aabkIter_succ_le_specMax [IsProbabilityMeasure μ] (hτ : 0 < τ)
    {α θ : ℝ} (hcoup : IsCoupling A p w α) (hf : StrongConvexOn Set.univ 1 f)
    {xHat : EuclideanSpace ℝ (Fin n)} (hxHat : A.toEuclideanLin xHat = b)
    (heb : HasBregmanErrorBound A b f xHat θ) (hx₀Star : x₀Star ∈ LinearMap.range Aᵀ.toEuclideanLin)
    (hstep : AABKStepAssumptions μ ℱ p σ I ε) (k : ℕ) (hη_nn : 0 ≤ η k)
    (hη_le : η k ≤ 1 / specMax (aabkMatrix A w α τ)) : μ[fun ω ↦ bregmanDist f
      (aabkDualIter A b w f x₀Star (fun t j ↦ I t j ω) (fun t j ↦ ε t j ω) η (k + 1))
      (aabkPrimalIter A b w f x₀Star (fun t j ↦ I t j ω) (fun t j ↦ ε t j ω) η (k + 1))
      xHat | ℱ k] ≤ᵐ[μ] fun ω ↦ (1 - (θ / frobNormSq A) * α * η k *
        (1 - η k * specMax (aabkMatrix A w α τ))) * bregmanDist f
          (aabkDualIter A b w f x₀Star (fun t j ↦ I t j ω) (fun t j ↦ ε t j ω) η k)
          (aabkPrimalIter A b w f x₀Star (fun t j ↦ I t j ω) (fun t j ↦ ε t j ω) η k) xHat +
        (η k ^ 2 / (2 * (τ : ℝ))) * noiseConst p w A σ :=
  condExp_bregmanDist_aabkIter_succ_le hτ hcoup hf hxHat heb hx₀Star hstep k le_rfl hη_nn hη_le

/-- Total-expectation form of Lemma `lem:descent` (`\label{lem:descent}`, Section 4.2, Appendix B.6)
for any spectral upper bound `U ≥ σ_{\max}(T)` and admissible step size `0 ≤ η k ≤ 1 / U`. -/
theorem integral_bregmanDist_aabkIter_succ_le [IsProbabilityMeasure μ] (hτ : 0 < τ)
    {α θ U : ℝ} (hcoup : IsCoupling A p w α) (hf : StrongConvexOn Set.univ 1 f)
    {xHat : EuclideanSpace ℝ (Fin n)} (hxHat : A.toEuclideanLin xHat = b)
    (heb : HasBregmanErrorBound A b f xHat θ) (hx₀Star : x₀Star ∈ LinearMap.range Aᵀ.toEuclideanLin)
    (hstep : AABKStepAssumptions μ ℱ p σ I ε) (k : ℕ) (hU : specMax (aabkMatrix A w α τ) ≤ U)
    (hη_nn : 0 ≤ η k) (hη_le : η k ≤ 1 / U) : ∫ ω, bregmanDist f
      (aabkDualIter A b w f x₀Star (fun t j ↦ I t j ω) (fun t j ↦ ε t j ω) η (k + 1))
      (aabkPrimalIter A b w f x₀Star (fun t j ↦ I t j ω) (fun t j ↦ ε t j ω) η (k + 1))
      xHat ∂μ ≤ (1 - (θ / frobNormSq A) * α * η k * (1 - η k * U)) * ∫ ω, bregmanDist f
        (aabkDualIter A b w f x₀Star (fun t j ↦ I t j ω) (fun t j ↦ ε t j ω) η k)
        (aabkPrimalIter A b w f x₀Star (fun t j ↦ I t j ω) (fun t j ↦ ε t j ω) η k) xHat ∂μ +
        (η k ^ 2 / (2 * (τ : ℝ))) * noiseConst p w A σ := by
  have hint_k := integrable_bregmanDist_aabkIter A b w hf x₀Star xHat hstep η k
  have hrhs_int : Integrable (fun ω ↦ (1 - (θ / frobNormSq A) * α * η k * (1 - η k * U)) *
      bregmanDist f (aabkDualIter A b w f x₀Star (fun t j ↦ I t j ω) (fun t j ↦ ε t j ω) η k)
        (aabkPrimalIter A b w f x₀Star (fun t j ↦ I t j ω) (fun t j ↦ ε t j ω) η k) xHat +
      (η k ^ 2 / (2 * (τ : ℝ))) * noiseConst p w A σ) μ :=
    (hint_k.const_mul _).add (integrable_const _)
  have hmono := integral_mono_ae integrable_condExp hrhs_int
    (condExp_bregmanDist_aabkIter_succ_le hτ hcoup hf hxHat heb hx₀Star hstep k hU hη_nn hη_le)
  rwa [integral_condExp (ℱ.le k), integral_add (hint_k.const_mul _) (integrable_const _),
    integral_const_mul, integral_const, probReal_univ, one_smul] at hmono

/-- Total-expectation form of Lemma `lem:descent` (`\label{lem:descent}`) specialized to
`U = σ_{\max}(T)`. -/
theorem integral_bregmanDist_aabkIter_succ_le_specMax [IsProbabilityMeasure μ] (hτ : 0 < τ)
    {α θ : ℝ} (hcoup : IsCoupling A p w α) (hf : StrongConvexOn Set.univ 1 f)
    {xHat : EuclideanSpace ℝ (Fin n)} (hxHat : A.toEuclideanLin xHat = b)
    (heb : HasBregmanErrorBound A b f xHat θ) (hx₀Star : x₀Star ∈ LinearMap.range Aᵀ.toEuclideanLin)
    (hstep : AABKStepAssumptions μ ℱ p σ I ε) (k : ℕ) (hη_nn : 0 ≤ η k)
    (hη_le : η k ≤ 1 / specMax (aabkMatrix A w α τ)) : ∫ ω, bregmanDist f
      (aabkDualIter A b w f x₀Star (fun t j ↦ I t j ω) (fun t j ↦ ε t j ω) η (k + 1))
      (aabkPrimalIter A b w f x₀Star (fun t j ↦ I t j ω) (fun t j ↦ ε t j ω) η (k + 1))
      xHat ∂μ ≤ (1 - (θ / frobNormSq A) * α * η k *
        (1 - η k * specMax (aabkMatrix A w α τ))) * ∫ ω, bregmanDist f
          (aabkDualIter A b w f x₀Star (fun t j ↦ I t j ω) (fun t j ↦ ε t j ω) η k)
          (aabkPrimalIter A b w f x₀Star (fun t j ↦ I t j ω) (fun t j ↦ ε t j ω) η k) xHat ∂μ +
        (η k ^ 2 / (2 * (τ : ℝ))) * noiseConst p w A σ :=
  integral_bregmanDist_aabkIter_succ_le hτ hcoup hf hxHat heb hx₀Star hstep k le_rfl hη_nn hη_le

end DescentTheorems

end StochasticDescent

end Papers.arxiv_2607_16003
