module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Achraf Badahmane, Issa Ezzagouri, Xian-Ming
   GU, "A randomized global GMRES method for linear systems with multiple right-hand sides",
   arXiv:2602.14786v3, https://arxiv.org/abs/2602.14786. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.ObliviousSketch.Defs
public import Papers.arxiv_2602_14786.RGlGMRES

import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# Oblivious Subspace Embedding Formulations of RGl-GMRES Proposition 3.3 and Theorem 3.1

Probabilistic $(r, \varepsilon, \delta)$-oblivious subspace embedding counterparts of
Proposition 3.3 and Theorem 3.1 of
`arXiv:2602.14786v3` (`main.tex`), complementing the deterministic-conditioned versions in
`Papers.arxiv_2602_14786.RGlGMRES`:

1. **Norm-form subspace embedding bounds**: `rglGMRES_residual_le_glGMRES_of_normEmbedding`,
   `rglGMRES_residual_sq_le_glGMRES_of_normEmbedding`, and the $\varepsilon < 1/3$ conversion to
   squared-norm distortion via `Matrix.IsNormSubspaceEmbedding.to_isSubspaceEmbedding_of_lt`.
2. **Squared-norm oblivious subspace embeddings (`IsSquaredObliviousSubspaceEmbedding`)**:
   probability measures $\mu$ on `Matrix (Fin ℓ) (Fin n) ℝ` ensuring
   `Θ.IsSubspaceEmbedding W ε` with probability at least $1 - \delta$ for every $r$-dimensional
   subspace $W$, with rank monotonicity up to `r ≤ n` and bridge from PaperLib's
   `Matrix.IsObliviousSubspaceEmbedding` (for `ε < 1/3`, producing distortion `3 * ε`).
3. **Probabilistic Proposition 3.3 and Theorem 3.1**: whenever the Krylov column subspace
   $\mathcal{W}_{k+1}(A, B - A X_0)$ has dimension at most $r \le n$ (in particular when
   $\min(n, s(k + 1)) \le r \le n$), the Proposition 3.3 residual comparison and Theorem 3.1
   Vandermonde and min-max convergence bounds hold with $\mu$-probability at least $1 - \delta$.
4. **Non-vacuity and sharpness witnesses**: a non-Dirac two-point OSE measure
   `witnessOSEMeasure = (3/4) • dirac witnessTheta + (1/4) • dirac witnessBadTheta` on `Fin 2`
   witnessing the probabilistic bounds with `1 - δ = 3/4`, a positive-measure (`δ = 1/4`) failure
   witness proving `1 - δ` cannot be improved to `1`, and a `Fin 4`, `s = 2`, `k = 1` witness
   showing $\dim \mathcal{W}_{k+1}(A, R_0) = 4 > k + 1$.

## Main declarations

- `Papers.arxiv_2602_14786.rglGMRES_residual_le_glGMRES_of_normEmbedding`,
  `Papers.arxiv_2602_14786.rglGMRES_residual_sq_le_glGMRES_of_normEmbedding`.
- `Papers.arxiv_2602_14786.IsSquaredObliviousSubspaceEmbedding`,
  `Papers.arxiv_2602_14786.IsSquaredObliviousSubspaceEmbedding.prob_subspace_ge_of_finrank_le`,
  `Papers.arxiv_2602_14786.isSquaredObliviousSubspaceEmbedding_of_isObliviousSubspaceEmbedding`.
- `Papers.arxiv_2602_14786.probReal_rglGMRES_residual_sq_le_glGMRES_of_sqOSE`,
  `Papers.arxiv_2602_14786.probReal_rglGMRES_residual_sq_le_glGMRES_of_sqOSE_mul`,
  `Papers.arxiv_2602_14786.probReal_rglGMRES_residual_le_glGMRES_of_OSE`,
  `Papers.arxiv_2602_14786.probReal_rglGMRES_residual_sq_le_glGMRES_of_OSE_lt`.
- `Papers.arxiv_2602_14786.probReal_rglGMRES_normalized_residual_bound_of_isUnit_of_sqOSE`,
  `Papers.arxiv_2602_14786.probReal_rglGMRES_normalized_residual_bound_of_injOn_of_sqOSE`,
  `Papers.arxiv_2602_14786.probReal_rglGMRES_residual_minmax_bound_spectrum_of_sqOSE`,
  `Papers.arxiv_2602_14786.probReal_rglGMRES_residual_minmax_bound_real_of_sqOSE`,
  `Papers.arxiv_2602_14786.probReal_rglGMRES_residual_minmax_bound_spectrum_of_OSE`.
- `Papers.arxiv_2602_14786.exists_probReal_rglGMRES_ose_witness_fin_two`,
  `Papers.arxiv_2602_14786.exists_ose_bad_realization_fin_two`,
  `Papers.arxiv_2602_14786.exists_finrank_krylovColSubspace_gt_succ`.
-/

public section

namespace Papers.arxiv_2602_14786

open MeasureTheory Polynomial
open scoped ComplexOrder InnerProductSpace Matrix Matrix.Norms.Frobenius

/-! ### Norm-form subspace embedding Proposition 3.3 -/

section NormEmbeddingProp33

variable {ℓ n s : Type*} [Fintype ℓ] [Fintype n] [DecidableEq n] [Fintype s]

/-- Norm-form subspace embedding version of Proposition 3.3: if $\Theta$
satisfies `Matrix.IsNormSubspaceEmbedding` with parameter $\varepsilon \in [0, 1)$ on
`krylovColSubspace A (B - A * X₀) (k + 1)`, then
$\|B - A X_k^r\|_F \le \frac{1 + \varepsilon}{1 - \varepsilon} \|B - A X_k\|_F$. -/
theorem rglGMRES_residual_le_glGMRES_of_normEmbedding {Θ : Matrix ℓ n ℝ} {A : Matrix n n ℝ}
    {B X₀ Xk Xkr : Matrix n s ℝ} {k : ℕ} {ε : ℝ}
    (hΘ : Θ.IsNormSubspaceEmbedding (krylovColSubspace A (B - A * X₀) (k + 1)) ε)
    (hXk : IsGlGMRESSol A B X₀ k Xk)
    (hXkr : IsRGlGMRESSol A B X₀ Θ k Xkr) :
    ‖B - A * Xkr‖ ≤ ((1 + ε) / (1 - ε)) * ‖B - A * Xk‖ := by
  let R₀ := B - A * X₀
  let Rk := B - A * Xk
  let Rkr := B - A * Xkr
  have hRk_mem : Rk ∈ globalKrylovSubspace A R₀ (k + 1) :=
    residual_mem_globalKrylovSubspace_succ hXk.1
  have hRkr_mem : Rkr ∈ globalKrylovSubspace A R₀ (k + 1) :=
    residual_mem_globalKrylovSubspace_succ hXkr.1
  have hlo : (1 - ε) ^ 2 * ‖Rkr‖ ^ 2 ≤ ‖Θ * Rkr‖ ^ 2 := by
    rw [frobenius_norm_sq_eq_sum_colVec Rkr, frobenius_norm_sq_eq_sum_colVec (Θ * Rkr),
      Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [colVec_mul]
    exact hΘ.le_norm_sq (colVec_mem_krylovColSubspace hRkr_mem j)
  have hhi : ‖Θ * Rk‖ ^ 2 ≤ (1 + ε) ^ 2 * ‖Rk‖ ^ 2 := by
    rw [frobenius_norm_sq_eq_sum_colVec Rk, frobenius_norm_sq_eq_sum_colVec (Θ * Rk),
      Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [colVec_mul]
    exact hΘ.norm_sq_le (colVec_mem_krylovColSubspace hRk_mem j)
  have hopt_eq : (B - A * X₀) - A * (Xk - X₀) = Rk := by
    dsimp only [Rk]
    rw [Matrix.mul_sub]
    abel
  have hopt : ‖Θ * Rkr‖ ^ 2 ≤ ‖Θ * Rk‖ ^ 2 := by
    have hmin := hXkr.2 (Xk - X₀) hXk.1
    rw [hopt_eq] at hmin
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hmin
  have h1m : 0 < 1 - ε := hΘ.one_sub_pos
  have h1p : 0 ≤ 1 + ε := by linarith [hΘ.nonneg]
  have hsq : ((1 - ε) * ‖Rkr‖) ^ 2 ≤ ((1 + ε) * ‖Rk‖) ^ 2 := by
    calc
      ((1 - ε) * ‖Rkr‖) ^ 2 = (1 - ε) ^ 2 * ‖Rkr‖ ^ 2 := by ring
      _ ≤ ‖Θ * Rkr‖ ^ 2 := hlo
      _ ≤ ‖Θ * Rk‖ ^ 2 := hopt
      _ ≤ (1 + ε) ^ 2 * ‖Rk‖ ^ 2 := hhi
      _ = ((1 + ε) * ‖Rk‖) ^ 2 := by ring
  have hlin : (1 - ε) * ‖Rkr‖ ≤ (1 + ε) * ‖Rk‖ :=
    (sq_le_sq₀ (mul_nonneg h1m.le (norm_nonneg _)) (mul_nonneg h1p (norm_nonneg _))).mp hsq
  rw [div_mul_eq_mul_div, le_div_iff₀ h1m]
  linarith

/-- Squared-residual form of `rglGMRES_residual_le_glGMRES_of_normEmbedding`. -/
theorem rglGMRES_residual_sq_le_glGMRES_of_normEmbedding {Θ : Matrix ℓ n ℝ} {A : Matrix n n ℝ}
    {B X₀ Xk Xkr : Matrix n s ℝ} {k : ℕ} {ε : ℝ}
    (hΘ : Θ.IsNormSubspaceEmbedding (krylovColSubspace A (B - A * X₀) (k + 1)) ε)
    (hXk : IsGlGMRESSol A B X₀ k Xk)
    (hXkr : IsRGlGMRESSol A B X₀ Θ k Xkr) :
    ‖B - A * Xkr‖ ^ 2 ≤ ((1 + ε) / (1 - ε)) ^ 2 * ‖B - A * Xk‖ ^ 2 := by
  have hlin := rglGMRES_residual_le_glGMRES_of_normEmbedding hΘ hXk hXkr
  have hfac : 0 ≤ (1 + ε) / (1 - ε) := div_nonneg (by linarith [hΘ.nonneg]) hΘ.one_sub_pos.le
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) hlin 2

/-- When $\varepsilon < 1/3$, a norm-form $\varepsilon$-subspace embedding yields the
Proposition 3.3 bound with distortion parameter $3\varepsilon < 1$. -/
theorem rglGMRES_residual_sq_le_glGMRES_of_normEmbedding_lt {Θ : Matrix ℓ n ℝ} {A : Matrix n n ℝ}
    {B X₀ Xk Xkr : Matrix n s ℝ} {k : ℕ} {ε : ℝ}
    (hΘ : Θ.IsNormSubspaceEmbedding (krylovColSubspace A (B - A * X₀) (k + 1)) ε)
    (hε : ε < 1 / 3)
    (hXk : IsGlGMRESSol A B X₀ k Xk)
    (hXkr : IsRGlGMRESSol A B X₀ Θ k Xkr) :
    ‖B - A * Xkr‖ ^ 2 ≤ ((1 + 3 * ε) / (1 - 3 * ε)) * ‖B - A * Xk‖ ^ 2 :=
  rglGMRES_residual_sq_le_glGMRES (hΘ.to_isSubspaceEmbedding_of_lt hε) hXk hXkr

end NormEmbeddingProp33

/-! ### Measurability and squared-norm oblivious subspace embeddings -/

section SquaredOSE

/-- For any subspace `W ≤ EuclideanSpace ℝ (Fin n)` and `ε : ℝ`, the set of matrices
`Θ : Matrix (Fin ℓ) (Fin n) ℝ` satisfying `Θ.IsSubspaceEmbedding W ε` is closed. -/
theorem isClosed_setOf_isSubspaceEmbedding {ℓ n : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (ε : ℝ) :
    IsClosed {Θ : Matrix (Fin ℓ) (Fin n) ℝ | Θ.IsSubspaceEmbedding W ε} := by
  by_cases hε : 0 ≤ ε ∧ ε < 1
  · have hset : {Θ : Matrix (Fin ℓ) (Fin n) ℝ | Θ.IsSubspaceEmbedding W ε} =
        ⋂ y : EuclideanSpace ℝ (Fin n), ⋂ (_ : y ∈ W),
          {Θ : Matrix (Fin ℓ) (Fin n) ℝ |
            (1 - ε) * ‖y‖ ^ 2 ≤ ‖Θ.toEuclideanLin y‖ ^ 2 ∧
              ‖Θ.toEuclideanLin y‖ ^ 2 ≤ (1 + ε) * ‖y‖ ^ 2} := by
      ext Θ
      simp [Matrix.isSubspaceEmbedding_iff, hε]
    rw [hset]
    refine isClosed_iInter fun y ↦ isClosed_iInter fun _ ↦ ?_
    have hcont : Continuous fun Θ : Matrix (Fin ℓ) (Fin n) ℝ ↦ ‖Θ.toEuclideanLin y‖ ^ 2 := by
      refine (Continuous.norm ?_).pow 2
      refine (PiLp.continuous_toLp 2 (fun _ : Fin ℓ ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
      change Continuous fun Θ : Matrix (Fin ℓ) (Fin n) ℝ ↦ ∑ j : Fin n, Θ i j * y.ofLp j
      fun_prop
    exact (isClosed_le continuous_const hcont).inter (isClosed_le hcont continuous_const)
  · have hset : {Θ : Matrix (Fin ℓ) (Fin n) ℝ | Θ.IsSubspaceEmbedding W ε} = ∅ := by
      ext Θ
      simp only [Set.mem_ofPred_eq, Matrix.isSubspaceEmbedding_iff, Set.mem_empty_iff_false,
        iff_false, not_and]
      exact fun h0 h1 _ ↦ hε ⟨h0, h1⟩
    rw [hset]
    exact isClosed_empty

/-- For any subspace `W ≤ EuclideanSpace ℝ (Fin n)` and `ε : ℝ`, the set of matrices
`Θ : Matrix (Fin ℓ) (Fin n) ℝ` satisfying `Θ.IsSubspaceEmbedding W ε` is Borel measurable. -/
theorem measurableSet_setOf_isSubspaceEmbedding {ℓ n : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (ε : ℝ) :
    MeasurableSet {Θ : Matrix (Fin ℓ) (Fin n) ℝ | Θ.IsSubspaceEmbedding W ε} :=
  (isClosed_setOf_isSubspaceEmbedding W ε).measurableSet

/-- A probability measure `μ` on `Matrix (Fin ℓ) (Fin n) ℝ` is a squared-norm
`(r, ε, δ)`-*oblivious subspace embedding* if `0 ≤ ε < 1`, `0 ≤ δ ≤ 1`, and for every
`r`-dimensional subspace `W ≤ EuclideanSpace ℝ (Fin n)`, `Θ.IsSubspaceEmbedding W ε` holds
with `μ`-probability at least `1 - δ`. -/
@[nolint defsWithUnderscore]
def IsSquaredObliviousSubspaceEmbedding {ℓ n : ℕ}
    (μ : Measure (Matrix (Fin ℓ) (Fin n) ℝ)) (r : ℕ) (ε δ : ℝ) : Prop :=
  IsProbabilityMeasure μ ∧ 0 ≤ ε ∧ ε < 1 ∧ 0 ≤ δ ∧ δ ≤ 1 ∧
    ∀ W : Submodule ℝ (EuclideanSpace ℝ (Fin n)), Module.finrank ℝ W = r →
      1 - δ ≤ μ.real {Θ : Matrix (Fin ℓ) (Fin n) ℝ | Θ.IsSubspaceEmbedding W ε}

/-- Definitional unfolding of `IsSquaredObliviousSubspaceEmbedding`. -/
theorem isSquaredObliviousSubspaceEmbedding_def {ℓ n : ℕ}
    (μ : Measure (Matrix (Fin ℓ) (Fin n) ℝ)) (r : ℕ) (ε δ : ℝ) :
    IsSquaredObliviousSubspaceEmbedding μ r ε δ ↔
      IsProbabilityMeasure μ ∧ 0 ≤ ε ∧ ε < 1 ∧ 0 ≤ δ ∧ δ ≤ 1 ∧
        ∀ W : Submodule ℝ (EuclideanSpace ℝ (Fin n)), Module.finrank ℝ W = r →
          1 - δ ≤ μ.real {Θ : Matrix (Fin ℓ) (Fin n) ℝ | Θ.IsSubspaceEmbedding W ε} :=
  Iff.rfl

/-- Equivalence characterization of `IsSquaredObliviousSubspaceEmbedding`. -/
theorem isSquaredObliviousSubspaceEmbedding_iff {ℓ n : ℕ}
    {μ : Measure (Matrix (Fin ℓ) (Fin n) ℝ)} {r : ℕ} {ε δ : ℝ} :
    IsSquaredObliviousSubspaceEmbedding μ r ε δ ↔
      IsProbabilityMeasure μ ∧ 0 ≤ ε ∧ ε < 1 ∧ 0 ≤ δ ∧ δ ≤ 1 ∧
        ∀ W : Submodule ℝ (EuclideanSpace ℝ (Fin n)), Module.finrank ℝ W = r →
          1 - δ ≤ μ.real {Θ : Matrix (Fin ℓ) (Fin n) ℝ | Θ.IsSubspaceEmbedding W ε} :=
  Iff.rfl

/-- A squared-norm oblivious subspace embedding measure is a probability measure. -/
theorem IsSquaredObliviousSubspaceEmbedding.isProbabilityMeasure {ℓ n r : ℕ}
    {μ : Measure (Matrix (Fin ℓ) (Fin n) ℝ)} {ε δ : ℝ}
    (hμ : IsSquaredObliviousSubspaceEmbedding μ r ε δ) : IsProbabilityMeasure μ :=
  hμ.1

/-- The distortion parameter `ε` of a squared-norm oblivious subspace embedding is nonnegative. -/
theorem IsSquaredObliviousSubspaceEmbedding.eps_nonneg {ℓ n r : ℕ}
    {μ : Measure (Matrix (Fin ℓ) (Fin n) ℝ)} {ε δ : ℝ}
    (hμ : IsSquaredObliviousSubspaceEmbedding μ r ε δ) : 0 ≤ ε :=
  hμ.2.1

/-- The distortion parameter `ε` of a squared-norm oblivious subspace embedding is `< 1`. -/
theorem IsSquaredObliviousSubspaceEmbedding.eps_lt_one {ℓ n r : ℕ}
    {μ : Measure (Matrix (Fin ℓ) (Fin n) ℝ)} {ε δ : ℝ}
    (hμ : IsSquaredObliviousSubspaceEmbedding μ r ε δ) : ε < 1 :=
  hμ.2.2.1

/-- The failure probability `δ` of a squared-norm oblivious subspace embedding is nonnegative. -/
theorem IsSquaredObliviousSubspaceEmbedding.delta_nonneg {ℓ n r : ℕ}
    {μ : Measure (Matrix (Fin ℓ) (Fin n) ℝ)} {ε δ : ℝ}
    (hμ : IsSquaredObliviousSubspaceEmbedding μ r ε δ) : 0 ≤ δ :=
  hμ.2.2.2.1

/-- The failure probability `δ` of a squared-norm oblivious subspace embedding is at most `1`. -/
theorem IsSquaredObliviousSubspaceEmbedding.delta_le_one {ℓ n r : ℕ}
    {μ : Measure (Matrix (Fin ℓ) (Fin n) ℝ)} {ε δ : ℝ}
    (hμ : IsSquaredObliviousSubspaceEmbedding μ r ε δ) : δ ≤ 1 :=
  hμ.2.2.2.2.1

/-- Success-probability lower bound for any `r`-dimensional subspace `W`. -/
theorem IsSquaredObliviousSubspaceEmbedding.prob_subspace_ge {ℓ n r : ℕ}
    {μ : Measure (Matrix (Fin ℓ) (Fin n) ℝ)} {ε δ : ℝ}
    (hμ : IsSquaredObliviousSubspaceEmbedding μ r ε δ)
    {W : Submodule ℝ (EuclideanSpace ℝ (Fin n))} (hW : Module.finrank ℝ W = r) :
    1 - δ ≤ μ.real {Θ : Matrix (Fin ℓ) (Fin n) ℝ | Θ.IsSubspaceEmbedding W ε} :=
  hμ.2.2.2.2.2 W hW

/-- Monotonicity of a squared-norm oblivious subspace embedding in `ε ≤ ε' < 1`. -/
theorem IsSquaredObliviousSubspaceEmbedding.mono_eps {ℓ n r : ℕ}
    {μ : Measure (Matrix (Fin ℓ) (Fin n) ℝ)} {ε ε' δ : ℝ}
    (hμ : IsSquaredObliviousSubspaceEmbedding μ r ε δ) (hε : ε ≤ ε') (hε' : ε' < 1) :
    IsSquaredObliviousSubspaceEmbedding μ r ε' δ := by
  have := hμ.isProbabilityMeasure
  refine ⟨hμ.isProbabilityMeasure, hμ.eps_nonneg.trans hε, hε', hμ.delta_nonneg, hμ.delta_le_one,
    fun W hW ↦ ?_⟩
  have hsub : {Θ : Matrix (Fin ℓ) (Fin n) ℝ | Θ.IsSubspaceEmbedding W ε} ⊆
      {Θ : Matrix (Fin ℓ) (Fin n) ℝ | Θ.IsSubspaceEmbedding W ε'} :=
    fun _ hΘ ↦ hΘ.mono_eps hε hε'
  exact (hμ.prob_subspace_ge hW).trans (measureReal_mono hsub)

/-- Monotonicity of a squared-norm oblivious subspace embedding in `δ ≤ δ' ≤ 1`. -/
theorem IsSquaredObliviousSubspaceEmbedding.mono_delta {ℓ n r : ℕ}
    {μ : Measure (Matrix (Fin ℓ) (Fin n) ℝ)} {ε δ δ' : ℝ}
    (hμ : IsSquaredObliviousSubspaceEmbedding μ r ε δ) (hδ : δ ≤ δ') (hδ' : δ' ≤ 1) :
    IsSquaredObliviousSubspaceEmbedding μ r ε δ' :=
  ⟨hμ.isProbabilityMeasure, hμ.eps_nonneg, hμ.eps_lt_one, hμ.delta_nonneg.trans hδ, hδ',
    fun W hW ↦ (by linarith : 1 - δ' ≤ 1 - δ).trans (hμ.prob_subspace_ge hW)⟩

private lemma exists_le_submodule_finrank_eq_local {n r r' : ℕ}
    (W' : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (hW' : Module.finrank ℝ W' = r')
    (hr' : r' ≤ r) (hr : r ≤ n) :
    ∃ W : Submodule ℝ (EuclideanSpace ℝ (Fin n)), W' ≤ W ∧ Module.finrank ℝ W = r := by
  have hsum : Module.finrank ℝ W' + Module.finrank ℝ W'ᗮ =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) :=
    Submodule.finrank_add_finrank_orthogonal W'
  rw [finrank_euclideanSpace_fin, hW'] at hsum
  have hle : r - r' ≤ Module.finrank ℝ W'ᗮ := by omega
  let b := Module.finBasis ℝ W'ᗮ
  let v : Fin (r - r') → EuclideanSpace ℝ (Fin n) := fun j ↦ (b (Fin.castLE hle j) : _)
  have hv_lin : LinearIndependent ℝ v := by
    have hb := b.linearIndependent.comp (Fin.castLE hle) (Fin.castLE_injective hle)
    exact hb.map' W'ᗮ.subtype W'ᗮ.ker_subtype
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := Submodule.span ℝ (Set.range v)
  have hK_rank : Module.finrank ℝ K = r - r' := by
    dsimp only [K]
    rw [finrank_span_eq_card hv_lin, Fintype.card_fin]
  have hK_le : K ≤ W'ᗮ := Submodule.span_le.mpr (Set.range_subset_iff.mpr fun j ↦ (b _).2)
  have hdisj : W' ⊓ K = ⊥ :=
    eq_bot_iff.mpr fun x ⟨hxW', hxK⟩ ↦ W'.orthogonal_disjoint.le_bot ⟨hxW', hK_le hxK⟩
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq W' K
  rw [hW', hK_rank, hdisj, finrank_bot, add_zero] at hsup
  refine ⟨W' ⊔ K, le_sup_left, ?_⟩
  omega

/-- Monotonicity of `IsSquaredObliviousSubspaceEmbedding` in the dimension `r' ≤ r ≤ n`. -/
theorem IsSquaredObliviousSubspaceEmbedding.mono_rank {ℓ n r r' : ℕ}
    {μ : Measure (Matrix (Fin ℓ) (Fin n) ℝ)} {ε δ : ℝ}
    (hμ : IsSquaredObliviousSubspaceEmbedding μ r ε δ) (hr' : r' ≤ r) (hr : r ≤ n) :
    IsSquaredObliviousSubspaceEmbedding μ r' ε δ := by
  have := hμ.isProbabilityMeasure
  refine ⟨hμ.isProbabilityMeasure, hμ.eps_nonneg, hμ.eps_lt_one, hμ.delta_nonneg, hμ.delta_le_one,
    fun W' hW' ↦ ?_⟩
  obtain ⟨W, hW_le, hW_rank⟩ := exists_le_submodule_finrank_eq_local W' hW' hr' hr
  have hsub : {Θ : Matrix (Fin ℓ) (Fin n) ℝ | Θ.IsSubspaceEmbedding W ε} ⊆
      {Θ : Matrix (Fin ℓ) (Fin n) ℝ | Θ.IsSubspaceEmbedding W' ε} :=
    fun _ hΘ ↦ hΘ.mono hW_le
  exact (hμ.prob_subspace_ge hW_rank).trans (measureReal_mono hsub)

/-- Success-probability lower bound for any subspace `W` of dimension at most `r ≤ n`. -/
theorem IsSquaredObliviousSubspaceEmbedding.prob_subspace_ge_of_finrank_le {ℓ n r : ℕ}
    {μ : Measure (Matrix (Fin ℓ) (Fin n) ℝ)} {ε δ : ℝ}
    (hμ : IsSquaredObliviousSubspaceEmbedding μ r ε δ)
    {W : Submodule ℝ (EuclideanSpace ℝ (Fin n))} (hW : Module.finrank ℝ W ≤ r) (hr : r ≤ n) :
    1 - δ ≤ μ.real {Θ : Matrix (Fin ℓ) (Fin n) ℝ | Θ.IsSubspaceEmbedding W ε} :=
  (hμ.mono_rank hW hr).prob_subspace_ge rfl

/-- Success-probability lower bound for `Matrix.IsObliviousSubspaceEmbedding` on any subspace `W`
of dimension at most `r ≤ n`. -/
theorem prob_normSubspaceEmbedding_ge_of_finrank_le {ℓ n r : ℕ}
    {μ : Measure (Matrix (Fin ℓ) (Fin n) ℝ)} {ε δ : ℝ}
    (hμ : Matrix.IsObliviousSubspaceEmbedding μ r ε δ)
    {W : Submodule ℝ (EuclideanSpace ℝ (Fin n))} (hW : Module.finrank ℝ W ≤ r) (hr : r ≤ n) :
    1 - δ ≤ μ.real {Θ : Matrix (Fin ℓ) (Fin n) ℝ | Θ.IsNormSubspaceEmbedding W ε} :=
  (hμ.mono_rank hW hr).prob_subspace_ge rfl

/-- Every `Matrix.IsObliviousSubspaceEmbedding` with `ε < 1 / 3` induces a
`IsSquaredObliviousSubspaceEmbedding` with distortion parameter `3 * ε`. -/
theorem isSquaredObliviousSubspaceEmbedding_of_isObliviousSubspaceEmbedding {ℓ n r : ℕ}
    {μ : Measure (Matrix (Fin ℓ) (Fin n) ℝ)} {ε δ : ℝ}
    (hμ : Matrix.IsObliviousSubspaceEmbedding μ r ε δ) (hε : ε < 1 / 3) :
    IsSquaredObliviousSubspaceEmbedding μ r (3 * ε) δ := by
  have := hμ.isProbabilityMeasure
  refine ⟨hμ.isProbabilityMeasure, by linarith [hμ.eps_nonneg], by linarith, hμ.delta_nonneg,
    hμ.delta_le_one, fun W hW ↦ ?_⟩
  have hsub : {Θ : Matrix (Fin ℓ) (Fin n) ℝ | Θ.IsNormSubspaceEmbedding W ε} ⊆
      {Θ : Matrix (Fin ℓ) (Fin n) ℝ | Θ.IsSubspaceEmbedding W (3 * ε)} :=
    fun _ hΘ ↦ hΘ.to_isSubspaceEmbedding_of_lt hε
  exact (hμ.prob_subspace_ge hW).trans (measureReal_mono hsub)

end SquaredOSE

private lemma exists_isGlGMRESSol_unconditional_ose {n s : Type*} [Fintype n] [Fintype s]
    (A : Matrix n n ℝ) (B X₀ : Matrix n s ℝ) (k : ℕ) :
    ∃ Xk : Matrix n s ℝ, IsGlGMRESSol A B X₀ k Xk := by
  let R₀ : Matrix n s ℝ := B - A * X₀
  let Φ : Matrix n s ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (s × n) := Matrix.vecEuclideanEquiv ℝ n s
  let K : Submodule ℝ (Matrix n s ℝ) :=
    (globalKrylovSubspace A R₀ k).map (Matrix.mulLeftLinearMap ℝ s A)
  let U : Submodule ℝ (EuclideanSpace ℝ (s × n)) := K.map Φ.toLinearMap
  obtain ⟨Y, hYK, hΦY⟩ := Submodule.mem_map.mp (U.starProjection_apply_mem (Φ R₀))
  obtain ⟨Z₀, hZ₀, hAZ₀⟩ := Submodule.mem_map.mp hYK
  rw [Matrix.mulLeftLinearMap_apply] at hAZ₀
  refine ⟨X₀ + Z₀, (isGlGMRESSol_iff_frobeniusInner_eq_zero A B X₀ k (X₀ + Z₀)).mpr
    ⟨by rwa [add_sub_cancel_left], fun Z hZ ↦ ?_⟩⟩
  have hres : B - A * (X₀ + Z₀) = R₀ - A * Z₀ := by
    rw [Matrix.mul_add, ← sub_sub]
  have hAZ_U : Φ (A * Z) ∈ U :=
    Submodule.mem_map.mpr
      ⟨A * Z, Submodule.mem_map.mpr ⟨Z, hZ, Matrix.mulLeftLinearMap_apply A Z⟩, rfl⟩
  have hY_eq : Φ Y = U.starProjection (Φ R₀) := hΦY
  rw [hres, frobeniusInner_eq_inner, real_inner_comm, ← Matrix.inner_vecEuclideanEquiv]
  change ⟪Φ (R₀ - A * Z₀), Φ (A * Z)⟫_ℝ = 0
  rw [Φ.map_sub, hAZ₀, hY_eq]
  exact Submodule.starProjection_inner_eq_zero (K := U) (Φ R₀) (Φ (A * Z)) hAZ_U

/-! ### Probabilistic Proposition 3.3 and Theorem 3.1 -/

section ProbabilisticBounds

variable {ℓ n r k : ℕ} {s : Type*} [Fintype s]

/-- **Probabilistic Proposition 3.3**: under a squared-norm
`(r, ε, δ)`-oblivious subspace embedding $\mu$ with
$\dim \mathcal{W}_{k+1}(A, B - A X_0) \le r \le n$, the RGl-GMRES vs. Gl-GMRES squared-residual
bound $\|B - A X_k^r\|_F^2 \le \frac{1 + \varepsilon}{1 - \varepsilon} \|B - A X_k\|_F^2$ holds
simultaneously for all RGl-GMRES solutions `Xkr` with $\mu$-probability at least $1 - \delta$. -/
theorem probReal_rglGMRES_residual_sq_le_glGMRES_of_sqOSE
    {μ : Measure (Matrix (Fin ℓ) (Fin n) ℝ)} {ε δ : ℝ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B X₀ Xk : Matrix (Fin n) s ℝ}
    (hμ : IsSquaredObliviousSubspaceEmbedding μ r ε δ)
    (hdim : Module.finrank ℝ (krylovColSubspace A (B - A * X₀) (k + 1)) ≤ r)
    (hr : r ≤ n)
    (hXk : IsGlGMRESSol A B X₀ k Xk) :
    1 - δ ≤ μ.real {Θ : Matrix (Fin ℓ) (Fin n) ℝ |
      ∀ Xkr : Matrix (Fin n) s ℝ, IsRGlGMRESSol A B X₀ Θ k Xkr →
        ‖B - A * Xkr‖ ^ 2 ≤ ((1 + ε) / (1 - ε)) * ‖B - A * Xk‖ ^ 2} := by
  have := hμ.isProbabilityMeasure
  have hsub :
      {Θ : Matrix (Fin ℓ) (Fin n) ℝ |
        Θ.IsSubspaceEmbedding (krylovColSubspace A (B - A * X₀) (k + 1)) ε} ⊆
      {Θ : Matrix (Fin ℓ) (Fin n) ℝ |
        ∀ Xkr : Matrix (Fin n) s ℝ, IsRGlGMRESSol A B X₀ Θ k Xkr →
          ‖B - A * Xkr‖ ^ 2 ≤ ((1 + ε) / (1 - ε)) * ‖B - A * Xk‖ ^ 2} :=
    fun _ hΘ _ hXkr ↦ rglGMRES_residual_sq_le_glGMRES hΘ hXk hXkr
  exact (hμ.prob_subspace_ge_of_finrank_le hdim hr).trans (measureReal_mono hsub)

/-- **Probabilistic Proposition 3.3 with explicit multi-RHS rank condition**:
assuming $\min(n, s(k + 1)) \le r \le n$, the squared-residual comparison holds with
$\mu$-probability at least $1 - \delta$. -/
theorem probReal_rglGMRES_residual_sq_le_glGMRES_of_sqOSE_mul
    {μ : Measure (Matrix (Fin ℓ) (Fin n) ℝ)} {ε δ : ℝ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B X₀ Xk : Matrix (Fin n) s ℝ}
    (hμ : IsSquaredObliviousSubspaceEmbedding μ r ε δ)
    (hk : min n (Fintype.card s * (k + 1)) ≤ r)
    (hr : r ≤ n)
    (hXk : IsGlGMRESSol A B X₀ k Xk) :
    1 - δ ≤ μ.real {Θ : Matrix (Fin ℓ) (Fin n) ℝ |
      ∀ Xkr : Matrix (Fin n) s ℝ, IsRGlGMRESSol A B X₀ Θ k Xkr →
        ‖B - A * Xkr‖ ^ 2 ≤ ((1 + ε) / (1 - ε)) * ‖B - A * Xk‖ ^ 2} := by
  have hdim : Module.finrank ℝ (krylovColSubspace A (B - A * X₀) (k + 1)) ≤ r :=
    ((finrank_krylovColSubspace_le A (B - A * X₀) (k + 1)).trans_eq
      (by rw [Fintype.card_fin])).trans hk
  exact probReal_rglGMRES_residual_sq_le_glGMRES_of_sqOSE hμ hdim hr hXk

/-- Selector form of `probReal_rglGMRES_residual_sq_le_glGMRES_of_sqOSE` for any random RGl-GMRES
iterate mapping `Xkr : Matrix (Fin ℓ) (Fin n) ℝ → Matrix (Fin n) s ℝ`. -/
theorem probReal_rglGMRES_residual_sq_le_glGMRES_of_sqOSE_selector
    {μ : Measure (Matrix (Fin ℓ) (Fin n) ℝ)} {ε δ : ℝ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B X₀ Xk : Matrix (Fin n) s ℝ}
    {Xkr : Matrix (Fin ℓ) (Fin n) ℝ → Matrix (Fin n) s ℝ}
    (hμ : IsSquaredObliviousSubspaceEmbedding μ r ε δ)
    (hdim : Module.finrank ℝ (krylovColSubspace A (B - A * X₀) (k + 1)) ≤ r)
    (hr : r ≤ n)
    (hXk : IsGlGMRESSol A B X₀ k Xk)
    (hXkr : ∀ Θ, IsRGlGMRESSol A B X₀ Θ k (Xkr Θ)) :
    1 - δ ≤ μ.real {Θ : Matrix (Fin ℓ) (Fin n) ℝ |
      ‖B - A * Xkr Θ‖ ^ 2 ≤ ((1 + ε) / (1 - ε)) * ‖B - A * Xk‖ ^ 2} := by
  have := hμ.isProbabilityMeasure
  refine (probReal_rglGMRES_residual_sq_le_glGMRES_of_sqOSE hμ hdim hr hXk).trans
    (measureReal_mono ?_)
  intro Θ hΘ
  exact hΘ (Xkr Θ) (hXkr Θ)

/-- **Probabilistic Proposition 3.3 via PaperLib `Matrix.IsObliviousSubspaceEmbedding`**: for any
`(r, ε, δ)`-oblivious subspace embedding `μ` with `0 ≤ ε < 1`, the residual bound
$\|B - A X_k^r\|_F \le \frac{1 + \varepsilon}{1 - \varepsilon} \|B - A X_k\|_F$ holds with
`μ`-probability at least `1 - δ`. -/
theorem probReal_rglGMRES_residual_le_glGMRES_of_OSE
    {μ : Measure (Matrix (Fin ℓ) (Fin n) ℝ)} {ε δ : ℝ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B X₀ Xk : Matrix (Fin n) s ℝ}
    (hμ : Matrix.IsObliviousSubspaceEmbedding μ r ε δ)
    (hdim : Module.finrank ℝ (krylovColSubspace A (B - A * X₀) (k + 1)) ≤ r)
    (hr : r ≤ n)
    (hXk : IsGlGMRESSol A B X₀ k Xk) :
    1 - δ ≤ μ.real {Θ : Matrix (Fin ℓ) (Fin n) ℝ |
      ∀ Xkr : Matrix (Fin n) s ℝ, IsRGlGMRESSol A B X₀ Θ k Xkr →
        ‖B - A * Xkr‖ ≤ ((1 + ε) / (1 - ε)) * ‖B - A * Xk‖} := by
  have := hμ.isProbabilityMeasure
  have hsub :
      {Θ : Matrix (Fin ℓ) (Fin n) ℝ |
        Θ.IsNormSubspaceEmbedding (krylovColSubspace A (B - A * X₀) (k + 1)) ε} ⊆
      {Θ : Matrix (Fin ℓ) (Fin n) ℝ |
        ∀ Xkr : Matrix (Fin n) s ℝ, IsRGlGMRESSol A B X₀ Θ k Xkr →
          ‖B - A * Xkr‖ ≤ ((1 + ε) / (1 - ε)) * ‖B - A * Xk‖} :=
    fun _ hΘ _ hXkr ↦ rglGMRES_residual_le_glGMRES_of_normEmbedding hΘ hXk hXkr
  exact (prob_normSubspaceEmbedding_ge_of_finrank_le hμ hdim hr).trans (measureReal_mono hsub)

/-- **Probabilistic Proposition 3.3 via `Matrix.IsObliviousSubspaceEmbedding` (`ε < 1 / 3`)**:
with distortion `3 * ε < 1`, the squared-residual bound holds with factor `(1 + 3ε)/(1 - 3ε)` and
`μ`-probability at least `1 - δ`. -/
theorem probReal_rglGMRES_residual_sq_le_glGMRES_of_OSE_lt
    {μ : Measure (Matrix (Fin ℓ) (Fin n) ℝ)} {ε δ : ℝ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B X₀ Xk : Matrix (Fin n) s ℝ}
    (hμ : Matrix.IsObliviousSubspaceEmbedding μ r ε δ)
    (hε : ε < 1 / 3)
    (hdim : Module.finrank ℝ (krylovColSubspace A (B - A * X₀) (k + 1)) ≤ r)
    (hr : r ≤ n)
    (hXk : IsGlGMRESSol A B X₀ k Xk) :
    1 - δ ≤ μ.real {Θ : Matrix (Fin ℓ) (Fin n) ℝ |
      ∀ Xkr : Matrix (Fin n) s ℝ, IsRGlGMRESSol A B X₀ Θ k Xkr →
        ‖B - A * Xkr‖ ^ 2 ≤ ((1 + 3 * ε) / (1 - 3 * ε)) * ‖B - A * Xk‖ ^ 2} :=
  probReal_rglGMRES_residual_sq_le_glGMRES_of_sqOSE
    (isSquaredObliviousSubspaceEmbedding_of_isObliviousSubspaceEmbedding hμ hε) hdim hr hXk

/-- **Probabilistic Theorem 3.1 (Eq. (3.12))**:
normalized Vandermonde residual bound under an `(r, ε, δ)` squared-norm oblivious subspace
embedding `μ` whenever $\dim \mathcal{W}_{k+1}(A, B - A X_0) \le r \le n$. -/
theorem probReal_rglGMRES_normalized_residual_bound_of_isUnit_of_sqOSE
    {μ : Measure (Matrix (Fin ℓ) (Fin n) ℝ)} {ε δ : ℝ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B X₀ : Matrix (Fin n) s ℝ}
    {Z : Matrix (Fin n) (Fin n) ℂ} {lam : Fin n → ℂ} {beta : Matrix (Fin n) s ℂ}
    (hμ : IsSquaredObliviousSubspaceEmbedding μ r ε δ)
    (hdim : Module.finrank ℝ (krylovColSubspace A (B - A * X₀) (k + 1)) ≤ r)
    (hr : r ≤ n)
    (hZ : IsUnit Z)
    (hA : A.map (algebraMap ℝ ℂ) = Z * Matrix.diagonal lam * Z⁻¹)
    (hR₀ : (B - A * X₀).map (algebraMap ℝ ℂ) = Z * beta)
    (hbeta : beta ≠ 0)
    (hVDV : IsUnit ((vandermondeMat lam k)ᴴ * normalizedWeightDiag beta * vandermondeMat lam k)) :
    let Γ := (1 + ε) / (1 - ε)
    let e₀ : Fin (k + 1) → ℂ := Pi.single 0 1
    0 < Γ ∧
      0 < (star e₀ ⬝ᵥ (((vandermondeMat lam k)ᴴ * normalizedWeightDiag beta *
        vandermondeMat lam k)⁻¹ *ᵥ e₀)).re ∧
      1 - δ ≤ μ.real {Θ : Matrix (Fin ℓ) (Fin n) ℝ |
        ∀ Xkr : Matrix (Fin n) s ℝ, IsRGlGMRESSol A B X₀ Θ k Xkr →
          ‖B - A * Xkr‖ ^ 2 / ‖beta‖ ^ 2 ≤ Γ * ((l2OperatorNorm Z) ^ 2 / (star e₀ ⬝ᵥ
            (((vandermondeMat lam k)ᴴ * normalizedWeightDiag beta *
              vandermondeMat lam k)⁻¹ *ᵥ e₀)).re)} := by
  dsimp only
  have := hμ.isProbabilityMeasure
  have hΓ : 0 < (1 + ε) / (1 - ε) :=
    div_pos (by linarith [hμ.eps_nonneg]) (sub_pos.mpr hμ.eps_lt_one)
  let e₀ : Fin (k + 1) → ℂ := Pi.single 0 1
  obtain ⟨Xk, hXk⟩ := exists_isGlGMRESSol_unconditional_ose A B X₀ k
  have hden : 0 < (star e₀ ⬝ᵥ (((vandermondeMat lam k)ᴴ * normalizedWeightDiag beta *
      vandermondeMat lam k)⁻¹ *ᵥ e₀)).re :=
    (glGMRES_normalized_residual_bound_of_isUnit hZ hA hR₀ hXk hbeta hVDV).1
  refine ⟨hΓ, hden, (hμ.prob_subspace_ge_of_finrank_le hdim hr).trans (measureReal_mono ?_)⟩
  intro Θ hΘ Xkr hXkr
  exact (rglGMRES_normalized_residual_bound_of_isUnit hΘ hXkr hZ hA hR₀ hbeta hVDV).2.2

/-- **Probabilistic Theorem 3.1 under distinct active eigenvalues**: normalized Vandermonde
residual bound under a squared-norm `(r, ε, δ)`-oblivious subspace embedding `μ`. -/
theorem probReal_rglGMRES_normalized_residual_bound_of_injOn_of_sqOSE
    {μ : Measure (Matrix (Fin ℓ) (Fin n) ℝ)} {ε δ : ℝ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B X₀ : Matrix (Fin n) s ℝ}
    {Z : Matrix (Fin n) (Fin n) ℂ} {lam : Fin n → ℂ} {beta : Matrix (Fin n) s ℂ}
    (hμ : IsSquaredObliviousSubspaceEmbedding μ r ε δ)
    (hdim : Module.finrank ℝ (krylovColSubspace A (B - A * X₀) (k + 1)) ≤ r)
    (hr : r ≤ n)
    (hZ : IsUnit Z)
    (hA : A.map (algebraMap ℝ ℂ) = Z * Matrix.diagonal lam * Z⁻¹)
    (hR₀ : (B - A * X₀).map (algebraMap ℝ ℂ) = Z * beta)
    (h : ∃ S : Finset (Fin n), k + 1 ≤ S.card ∧ Set.InjOn lam S ∧
      ∀ i ∈ S, 0 < ∑ j : s, ‖beta i j‖ ^ 2) :
    let Γ := (1 + ε) / (1 - ε)
    let e₀ : Fin (k + 1) → ℂ := Pi.single 0 1
    0 < Γ ∧
      0 < (star e₀ ⬝ᵥ (((vandermondeMat lam k)ᴴ * normalizedWeightDiag beta *
        vandermondeMat lam k)⁻¹ *ᵥ e₀)).re ∧
      1 - δ ≤ μ.real {Θ : Matrix (Fin ℓ) (Fin n) ℝ |
        ∀ Xkr : Matrix (Fin n) s ℝ, IsRGlGMRESSol A B X₀ Θ k Xkr →
          ‖B - A * Xkr‖ ^ 2 / ‖beta‖ ^ 2 ≤ Γ * ((l2OperatorNorm Z) ^ 2 / (star e₀ ⬝ᵥ
            (((vandermondeMat lam k)ᴴ * normalizedWeightDiag beta *
              vandermondeMat lam k)⁻¹ *ᵥ e₀)).re)} := by
  dsimp only
  have := hμ.isProbabilityMeasure
  have hΓ : 0 < (1 + ε) / (1 - ε) :=
    div_pos (by linarith [hμ.eps_nonneg]) (sub_pos.mpr hμ.eps_lt_one)
  let e₀ : Fin (k + 1) → ℂ := Pi.single 0 1
  obtain ⟨Xk, hXk⟩ := exists_isGlGMRESSol_unconditional_ose A B X₀ k
  have hden : 0 < (star e₀ ⬝ᵥ (((vandermondeMat lam k)ᴴ * normalizedWeightDiag beta *
      vandermondeMat lam k)⁻¹ *ᵥ e₀)).re :=
    (glGMRES_normalized_residual_bound_of_injOn hZ hA hR₀ hXk h).1
  refine ⟨hΓ, hden, (hμ.prob_subspace_ge_of_finrank_le hdim hr).trans (measureReal_mono ?_)⟩
  intro Θ hΘ Xkr hXkr
  exact (rglGMRES_normalized_residual_bound_of_injOn hΘ hXkr hZ hA hR₀ h).2.2

/-- **Probabilistic Theorem 3.1 (Eq. (3.13))**:
spectrum-formulated min-max polynomial convergence bound under a squared-norm
`(r, ε, δ)`-oblivious subspace embedding `μ`. -/
theorem probReal_rglGMRES_residual_minmax_bound_spectrum_of_sqOSE [NeZero n]
    {μ : Measure (Matrix (Fin ℓ) (Fin n) ℝ)} {ε δ : ℝ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B X₀ : Matrix (Fin n) s ℝ}
    {Z : Matrix (Fin n) (Fin n) ℂ} {lam : Fin n → ℂ}
    (hμ : IsSquaredObliviousSubspaceEmbedding μ r ε δ)
    (hdim : Module.finrank ℝ (krylovColSubspace A (B - A * X₀) (k + 1)) ≤ r)
    (hr : r ≤ n)
    (hZ : IsUnit Z)
    (hA : A.map (algebraMap ℝ ℂ) = Z * Matrix.diagonal lam * Z⁻¹) :
    1 - δ ≤ μ.real {Θ : Matrix (Fin ℓ) (Fin n) ℝ |
      ∀ Xkr : Matrix (Fin n) s ℝ, IsRGlGMRESSol A B X₀ Θ k Xkr →
        ‖B - A * Xkr‖ / ‖B - A * X₀‖ ≤ Real.sqrt ((1 + ε) / (1 - ε)) * Z.l2CondNumber *
          sInf ((fun p : ℂ[X] ↦
            sSup ((fun μ ↦ ‖p.eval μ‖) '' spectrum ℂ (A.map (algebraMap ℝ ℂ)))) ''
              Polynomial.residualPolySet ℂ k)} := by
  have := hμ.isProbabilityMeasure
  refine (hμ.prob_subspace_ge_of_finrank_le hdim hr).trans (measureReal_mono ?_)
  intro Θ hΘ Xkr hXkr
  exact rglGMRES_residual_minmax_bound_spectrum hΘ hXkr hZ hA

/-- **Probabilistic Theorem 3.1 (Eq. (3.13))**:
real-diagonalizable min-max polynomial convergence bound under a squared-norm
`(r, ε, δ)`-oblivious subspace embedding `μ`. -/
theorem probReal_rglGMRES_residual_minmax_bound_real_of_sqOSE [NeZero n]
    {μ : Measure (Matrix (Fin ℓ) (Fin n) ℝ)} {ε δ : ℝ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B X₀ : Matrix (Fin n) s ℝ}
    {Z : Matrix (Fin n) (Fin n) ℝ} {lam : Fin n → ℝ}
    (hμ : IsSquaredObliviousSubspaceEmbedding μ r ε δ)
    (hdim : Module.finrank ℝ (krylovColSubspace A (B - A * X₀) (k + 1)) ≤ r)
    (hr : r ≤ n)
    (hZ : IsUnit Z)
    (hA : A = Z * Matrix.diagonal lam * Z⁻¹) :
    1 - δ ≤ μ.real {Θ : Matrix (Fin ℓ) (Fin n) ℝ |
      ∀ Xkr : Matrix (Fin n) s ℝ, IsRGlGMRESSol A B X₀ Θ k Xkr →
        ‖B - A * Xkr‖ / ‖B - A * X₀‖ ≤ Real.sqrt ((1 + ε) / (1 - ε)) * Z.l2CondNumber *
          sInf ((fun p : ℂ[X] ↦
            Finset.univ.sup' Finset.univ_nonempty fun i ↦ ‖p.eval (lam i : ℂ)‖) ''
              Polynomial.residualPolySet ℂ k)} := by
  have := hμ.isProbabilityMeasure
  refine (hμ.prob_subspace_ge_of_finrank_le hdim hr).trans (measureReal_mono ?_)
  intro Θ hΘ Xkr hXkr
  exact rglGMRES_residual_minmax_bound_real hΘ hXkr hZ hA

/-- **Probabilistic Theorem 3.1 via PaperLib `Matrix.IsObliviousSubspaceEmbedding`**: for any
`(r, ε, δ)`-oblivious subspace embedding `μ` with `0 ≤ ε < 1`, the spectrum-formulated min-max
convergence bound holds with inflation factor `(1 + ε) / (1 - ε)` and `μ`-probability at least
`1 - δ`. -/
theorem probReal_rglGMRES_residual_minmax_bound_spectrum_of_OSE [NeZero n]
    {μ : Measure (Matrix (Fin ℓ) (Fin n) ℝ)} {ε δ : ℝ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B X₀ : Matrix (Fin n) s ℝ}
    {Z : Matrix (Fin n) (Fin n) ℂ} {lam : Fin n → ℂ}
    (hμ : Matrix.IsObliviousSubspaceEmbedding μ r ε δ)
    (hdim : Module.finrank ℝ (krylovColSubspace A (B - A * X₀) (k + 1)) ≤ r)
    (hr : r ≤ n)
    (hZ : IsUnit Z)
    (hA : A.map (algebraMap ℝ ℂ) = Z * Matrix.diagonal lam * Z⁻¹) :
    1 - δ ≤ μ.real {Θ : Matrix (Fin ℓ) (Fin n) ℝ |
      ∀ Xkr : Matrix (Fin n) s ℝ, IsRGlGMRESSol A B X₀ Θ k Xkr →
        ‖B - A * Xkr‖ / ‖B - A * X₀‖ ≤ ((1 + ε) / (1 - ε)) * Z.l2CondNumber *
          sInf ((fun p : ℂ[X] ↦
            sSup ((fun μ ↦ ‖p.eval μ‖) '' spectrum ℂ (A.map (algebraMap ℝ ℂ)))) ''
              Polynomial.residualPolySet ℂ k)} := by
  have := hμ.isProbabilityMeasure
  refine (prob_normSubspaceEmbedding_ge_of_finrank_le hμ hdim hr).trans (measureReal_mono ?_)
  intro Θ hΘ Xkr hXkr
  obtain ⟨Xk, hXk⟩ := exists_isGlGMRESSol_unconditional_ose A B X₀ k
  have hrgl := rglGMRES_residual_le_glGMRES_of_normEmbedding hΘ hXk hXkr
  have hgl := glGMRES_residual_minmax_bound_spectrum hZ hA hXk
  have hfac : 0 ≤ (1 + ε) / (1 - ε) := div_nonneg (by linarith [hΘ.nonneg]) hΘ.one_sub_pos.le
  have hrgl_div : ‖B - A * Xkr‖ / ‖B - A * X₀‖ ≤
      ((1 + ε) / (1 - ε)) * (‖B - A * Xk‖ / ‖B - A * X₀‖) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hrgl (norm_nonneg _)
  calc
    ‖B - A * Xkr‖ / ‖B - A * X₀‖
        ≤ ((1 + ε) / (1 - ε)) * (‖B - A * Xk‖ / ‖B - A * X₀‖) := hrgl_div
    _ ≤ ((1 + ε) / (1 - ε)) * (Z.l2CondNumber *
          sInf ((fun p : ℂ[X] ↦
            sSup ((fun μ ↦ ‖p.eval μ‖) '' spectrum ℂ (A.map (algebraMap ℝ ℂ)))) ''
              Polynomial.residualPolySet ℂ k)) := mul_le_mul_of_nonneg_left hgl hfac
    _ = ((1 + ε) / (1 - ε)) * Z.l2CondNumber *
          sInf ((fun p : ℂ[X] ↦
            sSup ((fun μ ↦ ‖p.eval μ‖) '' spectrum ℂ (A.map (algebraMap ℝ ℂ)))) ''
              Polynomial.residualPolySet ℂ k) := by ring

end ProbabilisticBounds

/-! ### Non-Dirac OSE witness, positive-measure failure sharpness, and multi-RHS dimension -/

section OSEWitnesses

private noncomputable def witnessA_ose : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 2 else if i = 0 ∧ j = 1 then 1
    else if i = 1 ∧ j = 1 then 3 else 0

private noncomputable def witnessZ_ose : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 then 1 else if j = 1 then 1 else 0

private noncomputable def witnessZInv_ose : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else if i = 0 ∧ j = 1 then -1
    else if i = 1 ∧ j = 1 then 1 else 0

private def witnessLamOse : Fin 2 → ℝ := fun i ↦ if i = 0 then 2 else 3

private noncomputable def witnessGoodTheta : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![1, (2⁻¹ : ℝ)]

private noncomputable def witnessBadTheta : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![1, 0]

private noncomputable def witnessOSEMeasure : Measure (Matrix (Fin 2) (Fin 2) ℝ) :=
  (3 / 4 : ENNReal) • Measure.dirac witnessGoodTheta +
    (1 / 4 : ENNReal) • Measure.dirac witnessBadTheta

private lemma witnessGoodTheta_ne_bad : witnessGoodTheta ≠ witnessBadTheta := by
  intro h
  have h11 := congr_fun (congr_fun h 1) 1
  simp [witnessGoodTheta, witnessBadTheta] at h11

private lemma witnessZ_ose_mul_inv : witnessZ_ose * witnessZInv_ose = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [witnessZ_ose, witnessZInv_ose, Matrix.mul_apply]

private lemma witnessZInv_ose_mul : witnessZInv_ose * witnessZ_ose = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [witnessZ_ose, witnessZInv_ose, Matrix.mul_apply]

private lemma witnessA_ose_diag :
    witnessA_ose = witnessZ_ose * Matrix.diagonal witnessLamOse * witnessZ_ose⁻¹ := by
  have hinv : witnessZ_ose⁻¹ = witnessZInv_ose := Matrix.inv_eq_left_inv witnessZInv_ose_mul
  rw [hinv]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [witnessA_ose, witnessZ_ose, witnessZInv_ose, witnessLamOse,
      Matrix.mul_apply, Matrix.diagonal]
  norm_num

private lemma isProbabilityMeasure_witnessOSEMeasure :
    IsProbabilityMeasure witnessOSEMeasure := by
  refine ⟨?_⟩
  rw [witnessOSEMeasure, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _),
    Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, smul_eq_mul, mul_one, mul_one,
    ← ENNReal.add_div]
  norm_num
  exact ENNReal.div_self (by norm_num) (by norm_num)

private lemma measureReal_good_le_witnessOSEMeasure
    {E : Set (Matrix (Fin 2) (Fin 2) ℝ)} (hgood : witnessGoodTheta ∈ E) :
    (3 / 4 : ℝ) ≤ witnessOSEMeasure.real E := by
  have := isProbabilityMeasure_witnessOSEMeasure
  have hdirac : (Measure.dirac witnessGoodTheta) E = 1 :=
    Measure.dirac_apply_of_mem hgood
  have hle : (3 / 4 : ENNReal) ≤ witnessOSEMeasure E := by
    rw [witnessOSEMeasure, add_apply, smul_apply, hdirac, smul_eq_mul, mul_one]
    exact le_self_add
  have hreal : ((3 / 4 : ENNReal).toReal) ≤ witnessOSEMeasure.real E :=
    ENNReal.toReal_mono (measure_ne_top witnessOSEMeasure E) hle
  have h34 : ((3 / 4 : ENNReal).toReal) = (3 / 4 : ℝ) := by norm_num
  rwa [h34] at hreal

private lemma dirac_singleton_eq_zero_of_ne {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {x y : α} (hxy : x ≠ y) :
    Measure.dirac x {y} = 0 := by
  rw [Measure.dirac_apply' _ (measurableSet_singleton _)]
  simp [hxy]

private lemma witnessOSEMeasure_ne_dirac (M : Matrix (Fin 2) (Fin 2) ℝ) :
    witnessOSEMeasure ≠ Measure.dirac M := by
  intro hEq
  have hgood_pt : witnessOSEMeasure {witnessGoodTheta} =
      Measure.dirac M {witnessGoodTheta} := by rw [hEq]
  have hbad_pt : witnessOSEMeasure {witnessBadTheta} =
      Measure.dirac M {witnessBadTheta} := by rw [hEq]
  have hgood_val : witnessOSEMeasure {witnessGoodTheta} = 3 / 4 := by
    rw [witnessOSEMeasure, add_apply, smul_apply, smul_apply,
      Measure.dirac_apply_of_mem (Set.mem_singleton _),
      dirac_singleton_eq_zero_of_ne witnessGoodTheta_ne_bad.symm]
    simp [smul_eq_mul]
  have hbad_val : witnessOSEMeasure {witnessBadTheta} = 1 / 4 := by
    rw [witnessOSEMeasure, add_apply, smul_apply, smul_apply,
      Measure.dirac_apply_of_mem (Set.mem_singleton _),
      dirac_singleton_eq_zero_of_ne witnessGoodTheta_ne_bad]
    simp [smul_eq_mul]
  by_cases hMg : witnessGoodTheta = M
  · subst hMg
    rw [dirac_singleton_eq_zero_of_ne witnessGoodTheta_ne_bad, hbad_val] at hbad_pt
    norm_num at hbad_pt
  · rw [dirac_singleton_eq_zero_of_ne (Ne.symm hMg), hgood_val] at hgood_pt
    norm_num at hgood_pt

/-- **Non-Dirac OSE joint witness**: `witnessOSEMeasure = (3/4) • dirac diag(1, 1/2) +
(1/4) • dirac diag(1, 0)` is a non-Dirac probability measure on `Matrix (Fin 2) (Fin 2) ℝ`
satisfying both `IsSquaredObliviousSubspaceEmbedding` and `Matrix.IsObliviousSubspaceEmbedding`
with `ε = 3/4` and `δ = 1/4` for every `r`, together with all hypotheses of probabilistic
Proposition 3.3 and Theorem 3.1 on the non-symmetric $2 \times 2$ multi-RHS system at $k = 1$. -/
theorem exists_probReal_rglGMRES_ose_witness_fin_two :
    ∃ (μ : Measure (Matrix (Fin 2) (Fin 2) ℝ))
      (A B X₀ Xk : Matrix (Fin 2) (Fin 2) ℝ)
      (Z : Matrix (Fin 2) (Fin 2) ℝ) (lam : Fin 2 → ℝ) (beta : Matrix (Fin 2) (Fin 2) ℝ)
      (ε δ : ℝ),
      (∀ M, μ ≠ Measure.dirac M) ∧
      0 < ε ∧ ε < 1 ∧ 0 < δ ∧ δ < 1 ∧
      Aᵀ ≠ A ∧
      (∀ r : ℕ, IsSquaredObliviousSubspaceEmbedding μ r ε δ) ∧
      (∀ r : ℕ, Matrix.IsObliviousSubspaceEmbedding μ r ε δ) ∧
      IsGlGMRESSol A B X₀ 1 Xk ∧
      IsUnit Z ∧
      A = Z * Matrix.diagonal lam * Z⁻¹ ∧
      B - A * X₀ = Z * beta ∧
      (∃ S : Finset (Fin 2), 2 ≤ S.card ∧ Set.InjOn lam S ∧
        ∀ i ∈ S, 0 < ∑ j : Fin 2, beta i j ^ 2) ∧
      1 - δ ≤ μ.real {Θ : Matrix (Fin 2) (Fin 2) ℝ |
        ∀ Xkr : Matrix (Fin 2) (Fin 2) ℝ, IsRGlGMRESSol A B X₀ Θ 1 Xkr →
          ‖B - A * Xkr‖ ^ 2 ≤ ((1 + ε) / (1 - ε)) * ‖B - A * Xk‖ ^ 2} ∧
      1 - δ ≤ μ.real {Θ : Matrix (Fin 2) (Fin 2) ℝ |
        ∀ Xkr : Matrix (Fin 2) (Fin 2) ℝ, IsRGlGMRESSol A B X₀ Θ 1 Xkr →
          ‖B - A * Xkr‖ / ‖B - A * X₀‖ ≤ Real.sqrt ((1 + ε) / (1 - ε)) * Z.l2CondNumber *
            sInf ((fun p : ℂ[X] ↦
              Finset.univ.sup' Finset.univ_nonempty fun i ↦ ‖p.eval (lam i : ℂ)‖) ''
                Polynomial.residualPolySet ℂ 1)} := by
  obtain ⟨Xk, hXk⟩ :=
    exists_isGlGMRESSol_unconditional_ose witnessA_ose (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 1
  have hsq : ∀ r : ℕ, IsSquaredObliviousSubspaceEmbedding witnessOSEMeasure r (3 / 4) (1 / 4) := by
    intro r
    refine ⟨isProbabilityMeasure_witnessOSEMeasure, by norm_num, by norm_num,
      by norm_num, by norm_num, fun W _ ↦ ?_⟩
    have hgood : witnessGoodTheta.IsSubspaceEmbedding W (3 / 4) :=
      (Matrix.isSubspaceEmbedding_fin_two_diagonal (𝕜 := ℝ)).2.mono le_top
    linarith [measureReal_good_le_witnessOSEMeasure
      (E := {Θ : Matrix (Fin 2) (Fin 2) ℝ | Θ.IsSubspaceEmbedding W (3 / 4)}) hgood]
  have hnorm :
      ∀ r : ℕ, Matrix.IsObliviousSubspaceEmbedding witnessOSEMeasure r (3 / 4) (1 / 4) := by
    intro r
    refine ⟨isProbabilityMeasure_witnessOSEMeasure, by norm_num, by norm_num,
      by norm_num, by norm_num, fun W _ ↦ ?_⟩
    have hgood : witnessGoodTheta.IsNormSubspaceEmbedding W (3 / 4) :=
      ((Matrix.isSubspaceEmbedding_fin_two_diagonal
        (𝕜 := ℝ)).2.mono le_top).to_isNormSubspaceEmbedding
    linarith [measureReal_good_le_witnessOSEMeasure
      (E := {Θ : Matrix (Fin 2) (Fin 2) ℝ | Θ.IsNormSubspaceEmbedding W (3 / 4)}) hgood]
  have hZunit : IsUnit witnessZ_ose :=
    ⟨⟨witnessZ_ose, witnessZInv_ose, witnessZ_ose_mul_inv, witnessZInv_ose_mul⟩, rfl⟩
  refine ⟨witnessOSEMeasure, witnessA_ose, 1, 0, Xk, witnessZ_ose, witnessLamOse,
    witnessZInv_ose, 3 / 4, 1 / 4, witnessOSEMeasure_ne_dirac, by norm_num, by norm_num,
    by norm_num, by norm_num, ?_, hsq, hnorm, hXk, hZunit, witnessA_ose_diag, ?_, ?_, ?_, ?_⟩
  · intro hsym
    have h01 := congr_fun (congr_fun hsym 0) 1
    simp [witnessA_ose] at h01
  · simp only [Matrix.mul_zero, sub_zero]
    exact witnessZ_ose_mul_inv.symm
  · refine ⟨Finset.univ, by simp, fun a _ b _ hab ↦ ?_, fun i _ ↦ ?_⟩
    · fin_cases a <;> fin_cases b <;> simp [witnessLamOse] at hab ⊢
    · fin_cases i <;> simp [witnessZInv_ose, Fin.sum_univ_two]
  · exact probReal_rglGMRES_residual_sq_le_glGMRES_of_sqOSE (hsq 2)
      ((Submodule.finrank_le _).trans_eq finrank_euclideanSpace_fin) le_rfl hXk
  · exact probReal_rglGMRES_residual_minmax_bound_real_of_sqOSE (hsq 2)
      ((Submodule.finrank_le _).trans_eq finrank_euclideanSpace_fin) le_rfl hZunit witnessA_ose_diag

/-- **Positive-measure OSE failure sharpness witness**: under `witnessOSEMeasure` with
`ε = 3/4` and `δ = 1/4 > 0`, on the non-symmetric $2 \times 2$ system with $A = \begin{pmatrix}
2 & 1 \\ 0 & 3 \end{pmatrix}$ and $B = \begin{pmatrix} 0 & 0 \\ 0 & 1 \end{pmatrix}$, $X_0 = 0$,
the event where an RGl-GMRES solution at step $k = 1$ fails Proposition 3.3 has $\mu$-measure at
least $\delta = 1/4$, and the success event has $\mu$-measure strictly less than $1$ (at most
$3/4$). -/
theorem exists_ose_bad_realization_fin_two :
    ∃ (μ : Measure (Matrix (Fin 2) (Fin 2) ℝ))
      (A B X₀ Xk : Matrix (Fin 2) (Fin 2) ℝ) (ε δ : ℝ),
      0 < ε ∧ ε < 1 ∧ 0 < δ ∧ δ < 1 ∧
      (∀ r : ℕ, IsSquaredObliviousSubspaceEmbedding μ r ε δ) ∧
      IsGlGMRESSol A B X₀ 1 Xk ∧
      0 < ‖B - A * Xk‖ ∧
      δ ≤ μ.real {Θ : Matrix (Fin 2) (Fin 2) ℝ |
        ∃ Xkr : Matrix (Fin 2) (Fin 2) ℝ, IsRGlGMRESSol A B X₀ Θ 1 Xkr ∧
          ¬ (‖B - A * Xkr‖ ^ 2 ≤ ((1 + ε) / (1 - ε)) * ‖B - A * Xk‖ ^ 2)} ∧
      μ.real {Θ : Matrix (Fin 2) (Fin 2) ℝ |
        ∀ Xkr : Matrix (Fin 2) (Fin 2) ℝ, IsRGlGMRESSol A B X₀ Θ 1 Xkr →
          ‖B - A * Xkr‖ ^ 2 ≤ ((1 + ε) / (1 - ε)) * ‖B - A * Xk‖ ^ 2} ≤ 1 - δ := by
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 0], ![0, 1]]
  let Xk : Matrix (Fin 2) (Fin 2) ℝ := (3 / 10 : ℝ) • B
  have hsq : ∀ r : ℕ, IsSquaredObliviousSubspaceEmbedding witnessOSEMeasure r (3 / 4) (1 / 4) := by
    intro r
    refine ⟨isProbabilityMeasure_witnessOSEMeasure, by norm_num, by norm_num,
      by norm_num, by norm_num, fun W _ ↦ ?_⟩
    have hgood : witnessGoodTheta.IsSubspaceEmbedding W (3 / 4) :=
      (Matrix.isSubspaceEmbedding_fin_two_diagonal (𝕜 := ℝ)).2.mono le_top
    linarith [measureReal_good_le_witnessOSEMeasure
      (E := {Θ : Matrix (Fin 2) (Fin 2) ℝ | Θ.IsSubspaceEmbedding W (3 / 4)}) hgood]
  have hXk_mem : Xk - 0 ∈ globalKrylovSubspace witnessA_ose (B - witnessA_ose * 0) 1 := by
    rw [sub_zero, Matrix.mul_zero, sub_zero]
    have hB_mem : B ∈ globalKrylovSubspace witnessA_ose B 1 := by
      simpa using pow_mul_mem_globalKrylovSubspace witnessA_ose B (by norm_num : 0 < 1)
    exact Submodule.smul_mem _ (3 / 10 : ℝ) hB_mem
  have hXk : IsGlGMRESSol witnessA_ose B 0 1 Xk := by
    refine (isGlGMRESSol_iff_frobeniusInner_eq_zero witnessA_ose B 0 1 Xk).mpr ⟨hXk_mem, ?_⟩
    intro Z hZ
    rw [Matrix.mul_zero, sub_zero, globalKrylovSubspace_def, Module.End.krylovSubspace_one,
      Submodule.mem_span_singleton] at hZ
    rcases hZ with ⟨c, rfl⟩
    rw [Matrix.mul_smul, frobeniusInner_smul_left]
    have h0 : frobeniusInner (witnessA_ose * B) (B - witnessA_ose * Xk) = 0 := by
      rw [frobeniusInner_eq_sum, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [B, Xk, witnessA_ose, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply,
        Matrix.of_apply, smul_eq_mul, Fin.sum_univ_two]
      norm_num
    rw [h0, mul_zero]
  have hXk_norm_sq : ‖B - witnessA_ose * Xk‖ ^ 2 = 1 / 10 := by
    rw [← frobeniusNorm_eq_norm, frobeniusNorm_sq, frobeniusInner_eq_sum, Fin.sum_univ_two,
      Fin.sum_univ_two]
    simp only [B, Xk, witnessA_ose, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply,
      Matrix.of_apply, smul_eq_mul, Fin.sum_univ_two]
    norm_num
  have hXk_pos : 0 < ‖B - witnessA_ose * Xk‖ := by
    by_contra hle
    have h0 : ‖B - witnessA_ose * Xk‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg _)
    rw [h0] at hXk_norm_sq
    norm_num at hXk_norm_sq
  have hXkr_bad : IsRGlGMRESSol witnessA_ose B 0 witnessBadTheta 1 0 := by
    refine ⟨by rw [sub_zero]; exact Submodule.zero_mem _, fun Z _ ↦ ?_⟩
    have hzero : witnessBadTheta * (B - witnessA_ose * 0) = 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [witnessBadTheta, B, witnessA_ose, Matrix.mul_apply]
    rw [hzero, norm_zero]
    exact norm_nonneg _
  have hfail : ¬ (‖B - witnessA_ose * (0 : Matrix (Fin 2) (Fin 2) ℝ)‖ ^ 2 ≤
      ((1 + (3 / 4 : ℝ)) / (1 - (3 / 4 : ℝ))) * ‖B - witnessA_ose * Xk‖ ^ 2) := by
    have hB_norm_sq : ‖B - witnessA_ose * (0 : Matrix (Fin 2) (Fin 2) ℝ)‖ ^ 2 = 1 := by
      rw [Matrix.mul_zero, sub_zero, ← frobeniusNorm_eq_norm, frobeniusNorm_sq,
        frobeniusInner_eq_sum, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [B]
    rw [hB_norm_sq, hXk_norm_sq]
    norm_num
  have hbad_mem : witnessBadTheta ∈ {Θ : Matrix (Fin 2) (Fin 2) ℝ |
      ∃ Xkr : Matrix (Fin 2) (Fin 2) ℝ, IsRGlGMRESSol witnessA_ose B 0 Θ 1 Xkr ∧
        ¬ (‖B - witnessA_ose * Xkr‖ ^ 2 ≤
          ((1 + (3 / 4 : ℝ)) / (1 - (3 / 4 : ℝ))) * ‖B - witnessA_ose * Xk‖ ^ 2)} :=
    ⟨0, hXkr_bad, hfail⟩
  have := isProbabilityMeasure_witnessOSEMeasure
  have hbad_pt : witnessOSEMeasure {witnessBadTheta} = (1 / 4 : ENNReal) := by
    rw [witnessOSEMeasure, add_apply, smul_apply, smul_apply,
      Measure.dirac_apply_of_mem (Set.mem_singleton _),
      dirac_singleton_eq_zero_of_ne witnessGoodTheta_ne_bad]
    simp [smul_eq_mul]
  have hbad_real : witnessOSEMeasure.real {witnessBadTheta} = (1 / 4 : ℝ) := by
    rw [Measure.real_def, hbad_pt]
    norm_num
  refine ⟨witnessOSEMeasure, witnessA_ose, B, 0, Xk, 3 / 4, 1 / 4, by norm_num, by norm_num,
    by norm_num, by norm_num, hsq, hXk, hXk_pos, ?_, ?_⟩
  · have hsub : ({witnessBadTheta} : Set (Matrix (Fin 2) (Fin 2) ℝ)) ⊆
        {Θ : Matrix (Fin 2) (Fin 2) ℝ |
          ∃ Xkr : Matrix (Fin 2) (Fin 2) ℝ, IsRGlGMRESSol witnessA_ose B 0 Θ 1 Xkr ∧
            ¬ (‖B - witnessA_ose * Xkr‖ ^ 2 ≤
              ((1 + (3 / 4 : ℝ)) / (1 - (3 / 4 : ℝ))) * ‖B - witnessA_ose * Xk‖ ^ 2)} := by
      intro Θ hΘ
      rw [Set.mem_singleton_iff.mp hΘ]
      exact hbad_mem
    exact hbad_real.symm.le.trans (measureReal_mono hsub)
  · have hsub_compl :
        {Θ : Matrix (Fin 2) (Fin 2) ℝ |
          ∀ Xkr : Matrix (Fin 2) (Fin 2) ℝ, IsRGlGMRESSol witnessA_ose B 0 Θ 1 Xkr →
            ‖B - witnessA_ose * Xkr‖ ^ 2 ≤
              ((1 + (3 / 4 : ℝ)) / (1 - (3 / 4 : ℝ))) * ‖B - witnessA_ose * Xk‖ ^ 2} ⊆
        ({witnessBadTheta}ᶜ : Set (Matrix (Fin 2) (Fin 2) ℝ)) := by
      intro Θ hΘ hEq
      rw [Set.mem_singleton_iff.mp hEq] at hΘ
      exact hfail (hΘ 0 hXkr_bad)
    have hcompl : witnessOSEMeasure.real ({witnessBadTheta}ᶜ : Set (Matrix (Fin 2) (Fin 2) ℝ)) =
        1 - 1 / 4 := by
      rw [measureReal_compl (measurableSet_singleton _), hbad_real, Measure.real_def, measure_univ,
        ENNReal.toReal_one]
    exact (measureReal_mono hsub_compl).trans hcompl.le

/-- **Multi-RHS Krylov column dimension witness**: for $n = 4$, $s = 2$, $k = 1$,
$\dim \mathcal{W}_{k+1}(A, R_0) = 4 > 2 = k + 1$, showing why an $(r, \varepsilon, \delta)$-OSE
must cover dimension at least $\dim \mathcal{W}_{k+1}(A, R_0)$ (up to $\min(n, s(k + 1))$)
rather than $k + 1$ alone when $s > 1$. -/
theorem exists_finrank_krylovColSubspace_gt_succ :
    ∃ (A : Matrix (Fin 4) (Fin 4) ℝ) (R₀ : Matrix (Fin 4) (Fin 2) ℝ),
      Module.finrank ℝ (krylovColSubspace A R₀ (1 + 1)) = 4 ∧
      1 + 1 < Module.finrank ℝ (krylovColSubspace A R₀ (1 + 1)) := by
  let A : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j ↦
    if (i = 2 ∧ j = 0) ∨ (i = 3 ∧ j = 1) then 1 else 0
  let R₀ : Matrix (Fin 4) (Fin 2) ℝ := Matrix.of fun i j ↦
    if (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 1) then 1 else 0
  let e : Fin 4 → EuclideanSpace ℝ (Fin 4) := fun i ↦ WithLp.toLp 2 (Pi.single i (1 : ℝ))
  have he0 : e 0 = colVec R₀ 0 := by
    apply WithLp.ofLp_injective 2
    ext i
    fin_cases i <;> simp [e, R₀, colVec_ofLp]
  have he1 : e 1 = colVec R₀ 1 := by
    apply WithLp.ofLp_injective 2
    ext i
    fin_cases i <;> simp [e, R₀, colVec_ofLp]
  have he2 : e 2 = colVec (A * R₀) 0 := by
    rw [colVec_mul]
    apply WithLp.ofLp_injective 2
    ext i
    fin_cases i <;>
      simp [e, A, R₀, colVec_ofLp, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        Matrix.mulVec, dotProduct]
  have he3 : e 3 = colVec (A * R₀) 1 := by
    rw [colVec_mul]
    apply WithLp.ofLp_injective 2
    ext i
    fin_cases i <;>
      simp [e, A, R₀, colVec_ofLp, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        Matrix.mulVec, dotProduct]
  have hR₀_mem : R₀ ∈ globalKrylovSubspace A R₀ (1 + 1) := by
    simpa using pow_mul_mem_globalKrylovSubspace A R₀ (by norm_num : 0 < 1 + 1)
  have hAR₀_mem : A * R₀ ∈ globalKrylovSubspace A R₀ (1 + 1) := by
    simpa using pow_mul_mem_globalKrylovSubspace A R₀ (by norm_num : 1 < 1 + 1)
  have hmem_e : ∀ i : Fin 4, e i ∈ krylovColSubspace A R₀ (1 + 1) := by
    intro i
    fin_cases i
    · change e 0 ∈ krylovColSubspace A R₀ (1 + 1)
      rw [he0]
      exact colVec_mem_krylovColSubspace hR₀_mem 0
    · change e 1 ∈ krylovColSubspace A R₀ (1 + 1)
      rw [he1]
      exact colVec_mem_krylovColSubspace hR₀_mem 1
    · change e 2 ∈ krylovColSubspace A R₀ (1 + 1)
      rw [he2]
      exact colVec_mem_krylovColSubspace hAR₀_mem 0
    · change e 3 ∈ krylovColSubspace A R₀ (1 + 1)
      rw [he3]
      exact colVec_mem_krylovColSubspace hAR₀_mem 1
  have htop : krylovColSubspace A R₀ (1 + 1) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hdecomp : x = ∑ i : Fin 4, x.ofLp i • e i := by
      apply WithLp.ofLp_injective 2
      ext r
      simp [e, Pi.single_apply, Finset.sum_apply]
    rw [hdecomp]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (hmem_e i)
  have hfin : Module.finrank ℝ (krylovColSubspace A R₀ (1 + 1)) = 4 := by
    rw [htop, finrank_top, finrank_euclideanSpace_fin]
  exact ⟨A, R₀, hfin, by omega⟩

end OSEWitnesses

end Papers.arxiv_2602_14786
